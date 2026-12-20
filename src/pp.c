/** @file
 * @brief Expand object macros and track the spelling location of tokens.
 */
#include "tool_version.h"
#include "lex.h"
typedef struct Macro Macro;
struct Macro {
  char *name, *body;
  Macro *next;
  int busy;
};
static Macro *macros;
static const char **dirs;
static int ndirs;
static FILE *try_header(char *path, size_t size, const char *dir,
                        const char *name) {
  size_t len = strlen(dir), n = strlen(name);
  if (len >= size - 1 || n > size - len - 2)
    error("include path too long");
  memcpy(path, dir, len);
  path[len] = '/';
  memcpy(path + len + 1, name, n + 1);
  return fopen(path, "r");
}
/* The optional side file maps each emitted token to its spelling site.
   All tokens introduced by an object macro point at its invocation. */
static FILE *locations;
static int origin_line, origin_column;
static void source_file(const char *path) {
  if (locations) {
    if (strpbrk(path, "\r\n"))
      error("newline in source path");
    fprintf(locations, "@%s\n", path);
  }
}
static Macro *lookup(char *s) {
  Macro *m;
  for (m = macros; m; m = m->next)
    if (EQS(s, m->name))
      return m;
  return NULL;
}
static void expand(char *s, int depth) {
  Macro *m = lookup(s);
  char word[LEN], *p;
  if (depth > 64)
    error("macro expansion too deep");
  if (!m || m->busy) {
    if (locations)
      fprintf(locations, "%d %d\n", origin_line, origin_column);
    printf("%s ", s);
    return;
  }
  m->busy = 1;
  p = m->body;
  while ((p = lex(p, word)) != NULL)
    expand(word, depth + 1);
  m->busy = 0;
}
static void process(FILE *f, const char *file, int depth) {
  char *dir = dupstr(file);
  char line[8192], s[LEN], cmd[LEN], name[LEN], path[2048], *p, *slash;
  int levels[64], seen[64], level = 0, on = 1, cond, saved;
  Macro *m;
  FILE *child;
  if (depth > 24)
    error("too many nested includes");
  source_file(file);
  slash = strrchr(dir, '/');
  if (slash)
    *slash = 0;
  else
    dir = ".";
  while (read_line(f, line)) {
    p = lex(line, s);
    if (!p) {
      puts("");
      continue;
    }
    if (!EQS(s, "#")) {
      do {
        if (on) {
          size_t start = (size_t)(p - line) - strlen(s);
          origin_line = physical_line[start];
          origin_column = physical_column[start];
          expand(s, 0);
        }
      } while ((p = lex(p, s)) != NULL);
      puts("");
      continue;
    }
    p = lex(p, cmd);
    if (!p)
      continue;
    p = lex(p, name);
    if (EQS(cmd, "ifdef") || EQS(cmd, "ifndef") || EQS(cmd, "if")) {
      if (!p || level == 64)
        error("bad conditional");
      levels[level] = on;
      seen[level++] = 0;
      if (EQS(cmd, "if")) {
        if (!EQS(name, "0") && !EQS(name, "1"))
          error("only #if 0 and #if 1 supported");
        cond = EQS(name, "1");
      } else
        cond = (lookup(name) != NULL) != EQS(cmd, "ifndef");
      on = on && cond;
    } else if (EQS(cmd, "else")) {
      if (!level || seen[level - 1]++)
        error("bad #else");
      on = levels[level - 1] && !on;
    } else if (EQS(cmd, "endif")) {
      if (!level)
        error("unmatched #endif");
      on = levels[--level];
    } else if (on) {
      if (!p)
        error("missing directive argument");
      if (EQS(cmd, "include")) {
        int quoted = *name == '"';
        if (quoted) {
          name[strlen(name) - 1] = 0;
          memmove(name, name + 1, strlen(name));
        } else if (EQS(name, "<")) {
          char *end = strchr(p, '>');
          if (!end || end - p >= LEN)
            error("bad header");
          *end = 0;
          strcpy(name, p);
          p = end + 1;
        } else
          error("expected header name");
        {
          int i;
          child = quoted ? try_header(path, sizeof path, dir, name) : NULL;
          for (i = 0; !child && i < ndirs; i++)
            child = try_header(path, sizeof path, dirs[i], name);
        }
        if (!child)
          error(name);
        saved = line_no;
        line_no = 0;
        process(child, path, depth + 1);
        source_file(file);
        line_no = saved;
        fclose(child);
      } else if (EQS(cmd, "define")) {
        char body[8192];
        size_t used = 0;
        if (*p == '(')
          error("function macros unsupported");
        body[0] = 0;
        while ((p = lex(p, s)) != NULL) {
          if (used + strlen(s) + 2 > sizeof body)
            error("macro too long");
          strcpy(body + used, s);
          used += strlen(s);
          body[used++] = ' ';
          body[used] = 0;
        }
        m = alloc_zero(sizeof *m);
        m->name = dupstr(name);
        m->body = dupstr(body);
        m->next = macros;
        macros = m;
      } else if (EQS(cmd, "undef")) {
        for (m = macros; m; m = m->next)
          if (EQS(m->name, name))
            m->name[0] = 0;
      } else
        error("unsupported directive");
    }
    while (p && (p = lex(p, s)) != NULL) {
    }
    puts("");
  }
  if (level || comment)
    error("unterminated conditional or comment");
}
static void command_macro(char option, char *arg) {
  Macro *m;
  char *name = dupstr(arg), *p = name;
  if (!isalpha((unsigned char)*p) && *p != '_')
    error("invalid macro name");
  while (isalnum((unsigned char)*p) || *p == '_')
    p++;
  if (p - name >= LEN || (*p && !(option == 'D' && *p == '=')))
    error("invalid macro name");
  if (option == 'U') {
    for (m = macros; m; m = m->next)
      if (EQS(m->name, name))
        m->name[0] = 0;
    free(name);
    return;
  }
  m = alloc_zero(sizeof *m);
  m->name = name;
  if (*p) {
    *p++ = 0;
    m->body = p;
  } else
    m->body = "1";
  m->next = macros;
  macros = m;
}
int main(int argc, char **argv) {
  FILE *f;
  int i = 3, standard = 1;
  if (version_requested(argc, argv))
    return 0;
  if (argc < 3)
    error("usage: cvmpp source include-dir [location-file] [-Ipath -Dname "
          "-Uname -nostdinc]");
  dirs = alloc_zero((size_t)argc * sizeof *dirs);
  f = fopen(argv[1], "r");
  if (!f)
    error(argv[1]);
  if (i < argc && argv[i][0] != '-') {
    locations = fopen(argv[i], "w");
    if (!locations)
      error(argv[i]);
    i++;
  }
  for (; i < argc; i++) {
    char *arg = argv[i], opt;
    if (EQS(arg, "-nostdinc")) {
      standard = 0;
      continue;
    }
    if (arg[0] != '-' || !arg[1] || !strchr("IDU", arg[1]))
      error("unknown preprocessor option");
    opt = arg[1];
    arg += 2;
    if (!*arg) {
      if (++i == argc)
        error("missing option argument");
      arg = argv[i];
    }
    if (opt == 'I')
      dirs[ndirs++] = arg;
    else
      command_macro(opt, arg);
  }
  if (standard)
    dirs[ndirs++] = argv[2];
  process(f, argv[1], 0);
  fclose(f);
  if (locations && fclose(locations))
    error("cannot write source locations");
  return ferror(stdout) != 0;
}

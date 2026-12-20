#ifdef CVM_BOOTSTRAP
#include "bootstrap.h"
#else
#include "common.h"
#endif
/* Consume one preprocessing token, preserving the literal spelling. */
static int comment;
/* Logical lines may span several physical lines via backslash-newline. */
static int physical_line[8192], physical_column[8192];
static char *lex(char *p, char *buf) {
  char *start, q;
  size_t len;
  const char *ops[] = {"<<=", ">>=", "...", "->", "++", "--", "<<", ">>",
                       "<=",  ">=",  "==",  "!=", "&&", "||", "*=", "/=",
                       "%=",  "+=",  "-=",  "&=", "^=", "|=", "##", NULL};
  int i;
  for (;;) {
    while (isspace((unsigned char)*p))
      p++;
    if (comment) {
      p = strstr(p, "*/");
      if (!p)
        return NULL;
      p += 2;
      comment = 0;
    } else if (!strncmp(p, "/*", 2)) {
      p += 2;
      comment = 1;
    } else
      break;
  }
  if (!*p)
    return NULL;
  start = p;
  if (*p == 'L' && (p[1] == '\'' || p[1] == '"'))
    p++;
  if (*p == '\'' || *p == '"') {
    q = *p++;
    while (*p && *p != q) {
      if (*p == '\\' && p[1])
        p++;
      p++;
    }
    if (!*p) {
      error("unterminated literal");
      return NULL;
    }
    p++;
  } else if (isalpha((unsigned char)*p) || *p == '_') {
    while (isalnum((unsigned char)*p) || *p == '_')
      p++;
  } else if (isdigit((unsigned char)*p) ||
             (*p == '.' && isdigit((unsigned char)p[1]))) {
    while (isalnum((unsigned char)*p) || *p == '.' || *p == '_') {
      if ((*p == 'e' || *p == 'E') && (p[1] == '+' || p[1] == '-'))
        p++;
      p++;
    }
  } else {
    for (i = 0; ops[i]; i++)
      if (!strncmp(p, ops[i], strlen(ops[i])))
        break;
    p += ops[i] ? strlen(ops[i]) : 1;
  }
  len = p - start;
  if (len >= LEN) {
    error("token too long");
    return NULL;
  }
  memcpy(buf, start, len);
  buf[len] = 0;
  return p;
}
static int read_line(FILE *f, char *line) {
  size_t n = 0;
  do {
    size_t start = n, i;
    if (!fgets(line + n, (int)(8192 - n), f)) {
      if (ferror(f))
        error("input error");
      return n != 0;
    }
    line_no++;
    n = strlen(line);
    if (n >= 8191) {
      error("line too long");
      return 0;
    }
    if (n && line[n - 1] == '\n')
      line[--n] = 0;
    if (n && line[n - 1] == '\r')
      line[--n] = 0;
    for (i = start; i <= n; i++) {
      physical_line[i] = line_no;
      physical_column[i] = (int)(i - start) + 1;
    }
    if (!n || line[n - 1] != '\\')
      return 1;
    line[--n] = 0;
  } while (1);
}

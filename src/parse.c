/** @file
 * @brief Parse the token stream and recover at grammar boundaries.
 */
#include "tool_version.h"
#include "tree.h"
#include <errno.h>
#include <limits.h>
#include <setjmp.h>

static int debug, link_locations;
static int errors, limit = 20, quiet;
static Node *last_error;
static jmp_buf *recovery;
enum Context { FILE_DECL, LOCAL_DECL, FIELD, STATEMENT, PARAMETER };
static Node *guard(enum Context context);

static Node *tok, *names;
static Node *node(char *k, char *s, Node *a, Node *b, Node *c) {
  Node *n = alloc_zero(sizeof *n);
  n->kind = k;
  n->s = s;
  n->line = line_no;
  n->a = a;
  n->b = b;
  n->c = c;
  return n;
}
/* Suppress follow-on messages until three shifts or a grammar boundary. */
static void diagnose(const char *message) {
  if (quiet || last_error == tok)
    return;
  last_error = tok;
  quiet = 3;
  fprintf(stderr, "%s:%d:%d: error: %s, got '%s'\n", tok->file,
          tok->source_line, tok->column, message, tok->s);
  if (++errors >= limit) {
    fprintf(stderr, "stopping after %d syntax error%s (limit reached)\n",
            errors, errors == 1 ? "" : "s");
    exit(1);
  }
}
static void panic(const char *message) {
  diagnose(message);
  longjmp(*recovery, 1);
}
static Node *bad_node(char *what) {
  return node("error", what, NULL, NULL, NULL);
}
static Node *take(void) {
  Node *n = tok;
  if (!n || IS(n, "end"))
    panic("unexpected end");
  if (quiet)
    --quiet;
  tok = n->next;
  line_no = tok->line;
  n->next = NULL;
  return n;
}
#define at(s1) EQS(tok->s, s1)
static int eat(char *s) {
  if (!at(s))
    return 0;
  take();
  if (EQS(s, ";") || EQS(s, "}") || EQS(s, ","))
    quiet = 0;
  return 1;
}
static int boundary(void) {
  return IS(tok, "end") || at("}") || at("case") || at("default");
}
static int expression_end(void) {
  return boundary() || at(";") || at(",") || at(")") || at("]") || at(":") ||
         at("{");
}
/* Insert a missing delimiter when the following token can still be used.
   The enclosing production consumes the lookahead, never a synthetic token. */
static void need(char *s) {
  char msg[64];
  if (eat(s))
    return;
  sprintf(msg, "expected '%s'", s);
  if (boundary() || at(";") || at("{") ||
      (EQS(s, ";") && (IS(tok, "kw") || IS(tok, "id"))) ||
      ((EQS(s, ")") || EQS(s, "]")) &&
       (expression_end() || IS(tok, "kw") || IS(tok, "id") || at("="))) ||
      EQS(s, ":") || EQS(s, "(")) {
    diagnose(msg);
    if (EQS(s, ";") || at("{"))
      quiet = 0;
    return;
  }
  panic(msg);
}
static char *id(void) {
  if (!IS(tok, "id"))
    panic("expected identifier");
  return take()->s;
}
static int alias(void) {
  Node *n;
  for (n = names; n; n = n->next)
    if (at(n->s))
      return IS(n, "alias");
  return 0;
}
/* Specifier classes distinguish qualifiers and storage from type names. */
enum { STORAGE = 1, SIMPLE, ENUM_TYPE, RECORD, ALIAS };
static int spec(void) {
  static char *words[] = {"auto",  "extern",   "static", "typedef",  "register",
                          "const", "volatile", "signed", "unsigned", "short",
                          "int",   "long",     "float",  "double",   "char",
                          "void",  "enum",     "struct", "union",    NULL};
  int i;
  for (i = 0; words[i]; i++)
    if (at(words[i])) {
      if (i < 7)
        return STORAGE;
      if (at("enum"))
        return ENUM_TYPE;
      if (at("struct") || at("union"))
        return RECORD;
      return SIMPLE;
    }
  return alias() ? ALIAS : 0;
}
/* A second unambiguous item start can stand in for a missing comma. */
static int more_items(int parameters) {
  if (eat(","))
    return 1;
  if (parameters ? spec()
                 : (IS(tok, "id") || IS(tok, "num") || IS(tok, "char") ||
                    IS(tok, "str"))) {
    diagnose("expected ','");
    quiet = 0;
    return 1;
  }
  return 0;
}
static Node *expr(int min), *decl(enum Context mode), *stmt(void),
    *declarator(int abstract);
static Node *specs(void) {
  Node *head = NULL, **end = &head, *n, *v, **field;
  int type = 0, k;
  while ((k = spec()) != 0) {
    if (k == ALIAS && type)
      break;
    if (k != STORAGE)
      type = 1;
    n = take();
    *end = n;
    end = &n->next;
    if (k == ENUM_TYPE || k == RECORD) {
      if (IS(tok, "id"))
        n->a = take();
      if (eat("{")) {
        field = &n->b;
        while (!at("}") && !IS(tok, "end")) {
          if (k == ENUM_TYPE) {
            v = node("enumerator", id(), NULL, NULL, NULL);
            if (eat("="))
              v->a = expr(2);
            *field = v;
            field = &v->next;
            if (!eat(","))
              break;
          } else {
            *field = guard(FIELD);
            field = &(*field)->next;
          }
        }
        need("}");
      } else if (!n->a)
        panic("missing type tag");
    }
  }
  if (!head)
    panic("expected type");
  return head;
}
static Node *declarator(int abstract) {
  Node *d, *params, **end, *p, *size;
  if (eat("*")) {
    params = NULL;
    end = &params;
    while (at("const") || at("volatile")) {
      *end = take();
      end = &(*end)->next;
    }
    return node("ptr", "-", declarator(abstract), params, NULL);
  }
  if (eat("(")) {
    d = declarator(abstract);
    need(")");
  } else if (IS(tok, "id"))
    d = take();
  else if (abstract)
    d = node("empty", "-", NULL, NULL, NULL);
  else
    panic("expected declarator");
  for (;;) {
    if (eat("[")) {
      size = at("]") ? NULL : expr(2);
      need("]");
      d = node("array", "-", d, size, NULL);
    } else if (eat("(")) {
      params = NULL;
      end = &params;
      if (!at(")"))
        do {
          if (eat("...")) {
            *end = node("ellipsis", "-", NULL, NULL, NULL);
            break;
          }
          p = guard(PARAMETER);
          *end = p;
          end = &p->next;
        } while (more_items(1));
      need(")");
      d = node("func", "-", d, params, NULL);
    } else
      return d;
  }
}
static int prec(char *s) {
  static char *groups[] = {",",     "= += -= *= /= %= <<= >>= &= ^= |=",
                           "?",     "||",
                           "&&",    "|",
                           "^",     "&",
                           "== !=", "< > <= >=",
                           "<< >>", "+ -",
                           "* / %", NULL};
  int i;
  char buf[8], group[64];
  if (strlen(s) > 3)
    return 0;
  sprintf(buf, " %s ", s);
  for (i = 0; groups[i]; i++) {
    sprintf(group, " %s ", groups[i]);
    if (strstr(group, buf))
      return i + 1;
  }
  return 0;
}
static Node *prefix(void) {
  Node *n, *a, *b, **end;
  char *op;
  if (eat("__cvm_va_arg")) {
    need("(");
    n = expr(2);
    need(",");
    a = specs();
    b = declarator(1);
    need(")");
    n = node("va-arg", "-", n, a, b);
  } else if (eat("__builtin_offsetof")) {
    need("(");
    a = specs();
    need(",");
    op = id();
    need(")");
    return node("offset", op, a, NULL, NULL);
  }
  else if (eat("sizeof")) {
    if (at("(")) {
      Node *save = take();
      if (spec()) {
        a = specs();
        b = declarator(1);
        need(")");
        return node("size-type", "-", a, b, NULL);
      }
      save->next = tok;
      tok = save;
    }
    return node("unary", "sizeof", prefix(), NULL, NULL);
  }
  else if (at("+") || at("-") || at("!") || at("~") || at("*") || at("&") ||
      at("++") || at("--")) {
    op = take()->s;
    return node("unary", op, prefix(), NULL, NULL);
  }
  else if (eat("(")) {
    if (spec()) {
      a = specs();
      b = declarator(1);
      need(")");
      return node("cast", "-", a, b, prefix());
    }
    n = expr(1);
    need(")");
  } else if (IS(tok, "id") || IS(tok, "num") || IS(tok, "str") ||
             IS(tok, "char"))
    n = take();
  else {
    diagnose("expected expression");
    n = bad_node("expression");
    while (!expression_end())
      take();
    return n;
  }
  for (;;) {
    if (eat("(")) {
      a = NULL;
      end = &a;
      if (!at(")"))
        do {
          *end = expr(2);
          end = &(*end)->next;
        } while (more_items(0));
      need(")");
      n = node("call", "-", n, a, NULL);
    } else if (eat("[")) {
      a = expr(1);
      need("]");
      n = node("index", "-", n, a, NULL);
    } else if (at(".") || at("->")) {
      op = take()->s;
      n = node("member", op, n, node("id", id(), NULL, NULL, NULL), NULL);
    } else if (at("++") || at("--"))
      n = node("post", take()->s, n, NULL, NULL);
    else
      break;
  }
  return n;
}
/* Assignment and the false arm of ?: associate to the right. */
static Node *expr(int min) {
  Node *n = prefix(), *mid;
  int p;
  char *op;
  while ((p = prec(tok->s)) >= min) {
    op = take()->s;
    if (p == 3) {
      mid = expr(1);
      need(":");
      n = node("choose", op, n, mid, expr(3));
    } else
      n = node(p == 2 ? "assign" : "binary", op, n, expr(p + (p != 2)), NULL);
  }
  return n;
}
static Node *init(void) {
  Node *head = NULL, **end = &head;
  if (!eat("{"))
    return expr(2);
  do {
    *end = init();
    end = &(*end)->next;
  } while (eat(",") && !at("}"));
  need("}");
  return node("list", "-", head, NULL, NULL);
}
static Node *decl(enum Context mode) {
  Node *d = node("decl", "-", specs(), NULL, NULL), *item, *n, *name,
       **end = &d->b;
  int td = 0;
  for (n = d->a; n; n = n->next)
    if (EQS(n->s, "typedef"))
      td = 1;
  if (eat(";"))
    return d;
  do {
    item = node("item", "-", declarator(0), NULL, NULL);
    *end = item;
    end = &item->next;
    for (n = item->a; !IS(n, "id"); n = n->a) {
    }
    if (mode != FIELD) {
      name = node(td ? "alias" : "ordinary", n->s, NULL, NULL, NULL);
      name->next = names;
      names = name;
    }
    if (mode == FILE_DECL && at("{")) {
      d->c = stmt();
      return d;
    }
    if (mode == FIELD && eat(":"))
      item->c = expr(2);
    else if (eat("="))
      item->b = init();
  } while (eat(","));
  need(";");
  return d;
}
static Node *statement(void);
static Node *stmt(void) {
  Node *start = tok, *n = statement();
  n->file = start->file;
  n->source_line = start->source_line;
  n->column = start->column;
  return n;
}
static Node *statement(void) {
  Node *n, *saved, **end;
  if (eat("{")) {
    saved = names;
    n = node("block", "-", NULL, NULL, NULL);
    end = &n->a;
    while (spec()) {
      *end = guard(LOCAL_DECL);
      end = &(*end)->next;
    }
    while (!at("}") && !IS(tok, "end")) {
      *end = guard(STATEMENT);
      end = &(*end)->next;
    }
    need("}");
    names = saved;
    return n;
  }
  if (IS(tok, "id") && EQS(tok->next->s, ":")) {
    n = node("label", id(), NULL, NULL, NULL);
    need(":");
    n->a = stmt();
    return n;
  }
  if (IS(tok, "kw") && !at("sizeof")) {
    n = take();
    n->kind = n->s;
    if (IS(n, "if") || IS(n, "switch") || IS(n, "while")) {
      need("(");
      n->a = expr(1);
      need(")");
      n->b = stmt();
      if (IS(n, "if") && eat("else"))
        n->c = stmt();
      return n;
    }
    if (IS(n, "for")) {
      need("(");
      if (!at(";"))
        n->a = expr(1);
      need(";");
      if (!at(";"))
        n->b = expr(1);
      need(";");
      n->c = node("step", "-", NULL, NULL, NULL);
      if (!at(")"))
        n->c->a = expr(1);
      need(")");
      n->c->b = stmt();
      return n;
    }
    if (IS(n, "do")) {
      n->b = stmt();
      need("while");
      need("(");
      n->a = expr(1);
      need(")");
    } else if (IS(n, "case") || IS(n, "default")) {
      if (IS(n, "case"))
        n->a = expr(2);
      need(":");
      n->b = stmt();
      return n;
    } else if (IS(n, "goto")) {
      if (link_locations)
        n->b = tok;
      n->s = id();
    } else if (IS(n, "return")) {
      if (!at(";"))
        n->a = expr(1);
    } else if (!IS(n, "break") && !IS(n, "continue"))
      panic("invalid statement");
  } else {
    n = node("eval", "-", NULL, NULL, NULL);
    if (!at(";"))
      n->a = expr(1);
  }
  need(";");
  return n;
}
/* Recover to the next sibling. Leave the closing token for its owner.
   A brace group skipped here is opaque, including semicolons inside it. */
static void synchronize(enum Context context, Node *start) {
  int braces = 0, parens = 0;
  while (!IS(tok, "end")) {
    if (!braces) {
      if (context == PARAMETER && !parens &&
          (at(",") || at(")") || at("{") || at(";") || at("}")))
        break;
      if (at(";")) {
        take();
        break;
      }
      if (at("}")) {
        if (context == FILE_DECL)
          take();
        break;
      }
      if (tok != start &&
          (at("case") || at("default") ||
           (context != STATEMENT && context != PARAMETER && spec())))
        break;
    }
    if (at("{"))
      ++braces;
    else if (at("}") && braces && --braces == 0) {
      take();
      break;
    } else if (at("("))
      ++parens;
    else if (at(")") && parens)
      --parens;
    take();
  }
  quiet = 0;
}

/* Each checkpoint owns one declaration, block item or formal parameter.
   On failure, discard any typedef bindings introduced by that item. */
static Node *guard(enum Context context) {
  jmp_buf here;
  jmp_buf *outer = recovery;
  Node *saved = names, *start = tok, *result;
  int before = errors;
  recovery = &here;
  if (setjmp(here)) {
    names = saved;
    result = bad_node("syntax");
    synchronize(context, start);
  } else {
    if (context == STATEMENT)
      result = stmt();
    else if (context == PARAMETER) {
      result = node("param", "-", specs(), NULL, NULL);
      result->b = declarator(1);
    } else
      result = decl(context);
    if (errors != before && !IS(result, "error")) {
      Node *wrapper = bad_node("recovered");
      wrapper->a = result;
      wrapper->line = start->line;
      result = wrapper;
    }
  }
  result->file = start->file;
  result->source_line = start->source_line;
  result->column = start->column;
  recovery = outer;
  /* A malformed item must not stall a list. Parameters can be empty
     on failure because their comma or closing parenthesis belongs to the
     caller. */
  if (tok == start && context != PARAMETER && !IS(tok, "end"))
    take();
  return result;
}

static void write_tree(Node *n) {
  for (; n; n = n->next) {
    if (link_locations && n->file && (IS(n, "id") || IS(n, "label")))
      printf("@%d:%d %s\n", n->source_line, n->column, n->file);
    else if (debug && n->file)
      printf("@%d %s\n", n->source_line, n->file);
    printf("%d %s %s\n", n->line, n->kind, n->s);
    write_tree(n->a);
    write_tree(n->b);
    write_tree(n->c);
  }
  puts("0");
}
static int error_limit(const char *s) {
  long n;
  char *end;
  errno = 0;
  n = strtol(s, &end, 10);
  if (errno || *end || n < 1 || n > INT_MAX)
    error("error limit must be a positive integer");
  return (int)n;
}

/* File markers can occur consecutively for empty or guarded includes. */
static void read_location(FILE *map, Node *token) {
  static char *file;
  char buf[8192];
  while (fgets(buf, sizeof buf, map)) {
    if (buf[0] == '@') {
      buf[strcspn(buf, "\n")] = 0;
      file = dupstr(buf + 1);
    } else {
      if (!token || !file ||
          sscanf(buf, "%d %d", &token->source_line, &token->column) != 2)
        error("bad source map");
      token->file = file;
      return;
    }
  }
  if (token || ferror(map))
    error("incomplete source map");
}

int main(int argc, char **argv) {
  char buf[LEN + 64], kind[16];
  int pos, col, i, partial = 0;
  Node **tail = &tok, *root = NULL, *prev = NULL;
  FILE *map = NULL;
  const char *setting = getenv("CVM_MAX_ERRORS");
  if (version_requested(argc, argv))
    return 0;
  if (setting)
    limit = error_limit(setting);
  for (i = 1; i < argc; i++) {
    if (EQS(argv[i], "-g"))
      debug = 1;
    else if (EQS(argv[i], "--link-locations"))
      link_locations = 1;
    else if (EQS(argv[i], "--partial"))
      partial = 1;
    else if (EQS(argv[i], "--max-errors") && i + 1 < argc)
      limit = error_limit(argv[++i]);
    else if (EQS(argv[i], "--locations") && i + 1 < argc && !map) {
      map = fopen(argv[++i], "r");
      if (!map)
        error("cannot open source map");
    } else
      error("usage: cvmparse [-g] [--link-locations] [--locations path] [--max-errors N] [--partial]");
  }
  while (fgets(buf, sizeof buf, stdin)) {
    if (sscanf(buf, "%d:%d %15s %n", &line_no, &col, kind, &pos) != 3) {
      col = 1;
      if (sscanf(buf, "%d %15s %n", &line_no, kind, &pos) != 2)
        error("bad token");
    }
    buf[strcspn(buf, "\n")] = 0;
    *tail = node(dupstr(kind), dupstr(buf + pos), NULL, NULL, NULL);
    prev = *tail;
    prev->file = "<stdin>";
    prev->source_line = line_no;
    prev->column = col;
    if (map)
      read_location(map, prev);
    tail = &(*tail)->next;
  }
  if (ferror(stdin))
    error("cannot read tokens");
  if (map) {
    read_location(map, NULL);
    fclose(map);
  }
  *tail = node("end", "<end>", NULL, NULL, NULL);
  (*tail)->file = prev ? prev->file : "<stdin>";
  (*tail)->source_line = prev ? prev->source_line : 1;
  (*tail)->column = prev ? prev->column + (int)strlen(prev->s) : 1;
  line_no = tok->line;
  tail = &root;
  while (!IS(tok, "end")) {
    *tail = guard(FILE_DECL);
    tail = &(*tail)->next;
  }
  if (!errors || partial) {
    puts(errors ? "CAST-ERROR1" : "CAST1");
    write_tree(root);
  }
  return errors || ferror(stdout);
}

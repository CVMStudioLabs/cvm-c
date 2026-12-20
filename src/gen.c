/** @file
 * @brief Translate CAST1 declaration trees to relocatable VM objects.
 */
#include "tool_version.h"
#include "cvm.h"
#include "fp_bits.h"
#include "cvm_ir.h"
#include "promote.h"
#include "tree.h"
#include <errno.h>
typedef struct Type Type;
typedef struct Sym Sym;

/* Type kinds: i integer, d real, v void, p pointer, a array, f function, s record.
   A Value carries a register and its type. place() yields an address,
   load() converts it to an rvalue. Struct values travel by address. */
struct Type {
  int size, uns;
  char kind;
  Type *base;
  Sym *fields;
  Node *params;
  int debug_id;
};
struct Sym {
  char *name, *label;
  Type *type;
  int offset;
  char kind;
  Sym *next;
  int debug_id;
};
typedef struct {
  int r;
  Type *t;
  int direct;
} Value;
static Type integer = {4, 0, 'i', NULL, NULL, NULL, 0},
            byte = {1, 0, 'i', NULL, NULL, NULL, 0};
static Sym *symbols, *addressed;
static Node *source;
static int debug, warn_shadow, warnings_fatal;
static int level = 2, compact = 1;
static Record *first, **tail = &first;
static int seq, regno, frame, fn, noemit;
static char *brk, *cont;
static Type *ret_type;
static Node *read_tree(void) {
  Node *head = NULL, **end = &head, *n;
  char line[8192], kind[20];
  int pos;
  for (;;) {
    if (!fgets(line, sizeof line, stdin))
      error("truncated tree");
    if (EQS(line, "0\n"))
      return head;
    n = alloc_zero(sizeof *n);
    if (*line == '@') {
      if (sscanf(line, "@%d:%d%n", &n->source_line, &n->column, &pos) != 2 &&
          sscanf(line, "@%d%n", &n->source_line, &pos) != 1)
        error("invalid location");
      if (line[pos] != ' ')
        error("invalid location");
      line[strcspn(line, "\n")] = 0;
      n->file = dupstr(line + pos + 1);
      if (!fgets(line, sizeof line, stdin))
        error("truncated location");
    }
    if (sscanf(line, "%d %19s %n", &line_no, kind, &pos) != 2)
      error("invalid tree");
    line[strcspn(line, "\n")] = 0;
    n->s = dupstr(line + pos);
    n->kind = dupstr(kind);
    n->line = line_no;
    n->a = read_tree();
    n->b = read_tree();
    n->c = read_tree();
    *end = n;
    end = &n->next;
  }
}
static char *label(void) {
  char buf[40];
  sprintf(buf, ".%d", ++seq);
  return dupstr(buf);
}
static char *userlabel(char *name) {
  char buf[LEN + 32];
  sprintf(buf, ".u%d_%s", fn, name);
  if (strlen(buf) >= LEN)
    error("label too long");
  return dupstr(buf);
}
static Record *emit(int op, Word a, Word b, Word c, char *name) {
  Record *r = alloc_zero(sizeof *r);
  if (debug && source) {
    r->file = source->file;
    r->line = source->source_line;
  }
  r->op = op;
  r->a = a;
  r->b = b;
  r->c = c;
  r->label = name ? name : "-";
  if (!noemit) {
    *tail = r;
    tail = &r->next;
  }
  return r;
}
#define ins(op, a, b, c) emit(op, a, b, c, NULL)
/* Debug records have no instruction width and are emitted only at -O0. */
static int next_type, next_variable;
static int debug_type(Type *t) {
  Sym *field;
  int base;
  if (!t)
    return 0;
  if (t->debug_id)
    return t->debug_id;
  t->debug_id = ++next_type;
  base = debug_type(t->base);
  printf("G T %d %c %d %d %d\n", t->debug_id, t->kind, t->size, t->uns, base);
  for (field = t->fields; field; field = field->next) {
    int id = debug_type(field->type);
    printf("G M %d %d %d %s\n", t->debug_id, id, field->offset, field->name);
  }
  return t->debug_id;
}
static void variable(Sym *s, char storage, int arg) {
  char buf[2 * LEN + 128];
  int id;
  if (!debug || !*s->name)
    return;
  id = debug_type(s->type);
  s->debug_id = ++next_variable;
  if (storage == 'g' || storage == 's' || storage == 'b')
    sprintf(buf, "D %s %c %d %d %s", s->label, storage, id, s->debug_id,
            s->name);
  else
    sprintf(buf, "V %d %c %d %d %s", s->offset, storage, id, s->debug_id,
            s->name);
  if (storage == 'g' || storage == 's')
    printf("G %s\n", buf);
  else {
    emit(DEBUG_RECORD, 0, 0, 0, dupstr(buf));
    if (storage == 'p') {
      sprintf(buf, "A %d %d", s->debug_id, arg);
      emit(DEBUG_RECORD, 0, 0, 0, dupstr(buf));
    }
  }
}
static void end_scope(Sym *saved) {
  Sym *s;
  if (debug)
    for (s = symbols; s && s != saved; s = s->next)
      if (s->debug_id) {
        char buf[48];
        sprintf(buf, "E %d", s->debug_id);
        emit(DEBUG_RECORD, 0, 0, 0, dupstr(buf));
      }
}
/** Prefix one binding or relocation without changing the stepping map. */
static void write_site(Node *site) {
  if (site && site->file && site->column > 0)
    printf("G P %d %d %s\n", site->source_line, site->column, site->file);
}
static void bind_site(Record *r, const Node *site) {
  if (site) {
    r->path = site->file;
    r->row = site->source_line;
    r->column = site->column;
  }
}
static void mark(char *s) { emit(LABEL, 0, 0, 0, s); }
static void jump(char *s) {
  if (!s)
    error("misplaced jump");
  emit(JMP, 0, 0, 0, s);
}
static void yes(int reg, char *s) { emit(JNZ, reg, 0, 0, s); }
static int imm(Word w) {
  int r = regno++;
  ins(IMM, r, w, 0);
  return r;
}
static int addr(char *name, Node *site) {
  int r = regno++;
  bind_site(emit(IMM, r, 0, 0, name), site);
  return r;
}
static int op2(int op, int a, int b) {
  int r = regno++;
  ins(op, r, a, b);
  return r;
}
static void zero(int r, char *s) {
  if (compact && level)
    emit(JZ, r, 0, 0, s);
  else
    yes(op2(EQ, r, imm(0)), s);
}
static Type *type(char k, int size, Type *base) {
  Type *t = alloc_zero(sizeof *t);
  t->kind = k;
  t->size = size;
  t->base = base;
  return t;
}
static Type *ptr(Type *base) { return type('p', 4, base); }
static Sym *add(Sym **head, char *name, Type *t, char k) {
  Sym *s = alloc_zero(sizeof *s);
  s->name = name;
  s->type = t;
  s->kind = k;
  s->next = *head;
  *head = s;
  return s;
}
static Sym *lookup(Sym *s, char *name) {
  for (; s; s = s->next)
    if (EQS(s->name, name))
      return s;
  return NULL;
}
static Sym *get(char *name) {
  Sym *s = lookup(symbols, name);
  if (!s) {
    fprintf(stderr, "unknown identifier: ");
    error(name);
  }
  return s;
}
static int has(Node *n, char *s) {
  for (; n; n = n->next)
    if (EQS(n->s, s))
      return 1;
  return 0;
}
static int decode(char *s, unsigned char *out) {
  int n = 0, i, c;
  char *end;
  if (*s == 'L')
    error("wide literal unsupported");
  for (s++; s[1]; s++) {
    c = (unsigned char)*s;
    if (c == '\\') {
      c = *++s;
      if (c >= '0' && c <= '7') {
        c -= '0';
        for (i = 1; i < 3 && s[1] >= '0' && s[1] <= '7'; i++)
          c = c * 8 + *++s - '0';
      } else if (c == 'x') {
        c = (int)strtoul(s + 1, &end, 16);
        if (end == s + 1)
          error("bad escape");
        s = end - 1;
      } else {
        char *esc = "abfnrtv", *p = strchr(esc, c);
        if (p)
          c = "\a\b\f\n\r\t\v"[p - esc];
      }
    }
    out[n++] = (unsigned char)c;
  }
  out[n] = 0;
  return n;
}
static Word constant(Node *n) {
  unsigned long v;
  char *end;
  unsigned char buf[LEN];
  Word a, b;
  if (!n)
    error("missing constant");
  if (IS(n, "num")) {
    errno = 0;
    v = strtoul(n->s, &end, 0);
    while (*end && strchr("ulUL", *end))
      end++;
    if (errno == ERANGE || *end || v > 4294967295UL)
      error("expected 32-bit integer");
    return (Word)v;
  }
  if (IS(n, "char") && decode(n->s, buf) == 1)
    return buf[0];
  if (IS(n, "id") && get(n->s)->kind == 'e')
    return (Word)get(n->s)->offset;
  if (IS(n, "unary")) {
    a = constant(n->a);
    if (EQS(n->s, "-"))
      return 0u - a;
    if (EQS(n->s, "+"))
      return a;
    if (EQS(n->s, "~"))
      return ~a;
    if (EQS(n->s, "!"))
      return !a;
  }
  if (IS(n, "binary")) {
    a = constant(n->a);
    b = constant(n->b);
    if (EQS(n->s, "+"))
      return a + b;
    if (EQS(n->s, "-"))
      return a - b;
    if (EQS(n->s, "*"))
      return a * b;
    if (EQS(n->s, "|"))
      return a | b;
    if (EQS(n->s, "<<") && b < 32)
      return a << b;
  }
  error("unsupported constant expression");
  return 0;
}
static Type *shape(Node *n, Type *t, char **name) {
  Type *u;
  Word count;
  if (IS(n, "id") || IS(n, "empty")) {
    *name = n->s;
    return t;
  }
  if (IS(n, "ptr"))
    u = ptr(t);
  else if (IS(n, "array")) {
    count = n->b ? constant(n->b) : 0;
    if (!t->size || count > MEMORY / (Word)t->size)
      error("invalid array size");
    u = type('a', (int)count * t->size, t);
  } else if (IS(n, "func")) {
    u = type('f', 0, t);
    u->params = n->b;
  } else {
    error("bad declarator");
    return NULL;
  }
  return shape(n->a, u, name);
}
static int alignment(Type *t) {
  int a = 1, k;
  Sym *f;
  if (t->kind == 'a')
    return alignment(t->base);
  if (t->kind == 'd')
    return 4;
  if (t->kind != 's')
    return t->size;
  for (f = t->fields; f; f = f->next) {
    k = alignment(f->type);
    if (k > a)
      a = k;
  }
  return a;
}
static Type *real_type(int size) {
  if (!compact)
    error("floating point requires CVM2");
  if (!fp_supported())
    error("compiler needs IEEE binary32 and binary64");
  return type('d', size, NULL);
}
static Type *base_type(Node *n) {
  Node *d, *i;
  Type *t, *base, *field;
  Sym *s;
  char *name, tag[LEN + 2];
  int offset, align, largest = 1, val = 0;
  if (has(n, "float") || has(n, "double")) {
    if (has(n, "unsigned") || has(n, "signed") || has(n, "short") ||
        has(n, "int") || has(n, "char") || has(n, "void") ||
        (has(n, "float") && (has(n, "double") || has(n, "long"))))
      error("invalid floating type");
    return real_type(has(n, "float") ? 4 : 8);
  }
  for (d = n; d; d = d->next) {
    if (IS(d, "id"))
      return get(d->s)->type;
    if (EQS(d->s, "enum")) {
      for (i = d->b; i; i = i->next) {
        if (i->a)
          val = (int)constant(i->a);
        add(&symbols, i->s, &integer, 'e')->offset = val++;
      }
      return &integer;
    }
    if (EQS(d->s, "struct") || EQS(d->s, "union")) {
      s = NULL;
      if (d->a) {
        sprintf(tag, "#%s", d->a->s);
        s = lookup(symbols, tag);
      }
      t = s ? s->type : type('s', 0, NULL);
      if (!s && d->a)
        add(&symbols, dupstr(tag), t, 't');
      for (i = d->b; i; i = i->next) {
        Node *j;
        base = base_type(i->a);
        for (j = i->b; j; j = j->next) {
          if (j->c)
            error("bitfields unsupported");
          field = shape(j->a, base, &name);
          if (!field->size)
            error("incomplete field");
          align = alignment(field);
          if (align > largest)
            largest = align;
          offset =
              EQS(d->s, "union") ? 0 : ((t->size + align - 1) / align) * align;
          if (offset > (int)MEMORY - field->size)
            error("struct too large");
          add(&t->fields, name, field, 'm')->offset = offset;
          if (offset + field->size > t->size)
            t->size = offset + field->size;
        }
      }
      t->size = (t->size + largest - 1) / largest * largest;
      return t;
    }
  }
  t = type(has(n, "void") ? 'v' : 'i',
           has(n, "void")    ? 0
           : has(n, "char")  ? 1
           : has(n, "short") ? 2
                             : 4,
           NULL);
  t->uns = has(n, "unsigned");
  return t;
}
static Value val(int r, Type *t) {
  Value v;
  v.r = r;
  v.t = t;
  v.direct = 0;
  return v;
}
static Value num(int r) { return val(r, &integer); }
static int narrow(int r, Type *t) {
  int shift;
  if (t->size == 4 || !t->size)
    return r;
  if (t->size != 1 && t->size != 2)
    error("invalid scalar width");
  shift = imm(32 - t->size * 8);
  return op2(t->uns ? SHR : SAR, op2(SHL, r, shift), shift);
}
static Sym *local(char *name, Type *t);
static Value location(Sym *s);
static Value eval(Node *n);
static Value binary(char *s, Value x, Value y);
#include "gen_float.h"
static Value place(Node *n) {
  Sym *s;
  Value x, y;
  if (IS(n, "id")) {
    s = get(n->s);
    if (s->kind == 'r')
      return location(s);
    if (s->kind == 'l') {
      int r = regno++;
      ins(LOCAL, r, s->offset, 0);
      return val(r, s->type);
    }
    if (s->label)
      return val(addr(s->label, n), s->type);
  } else if (IS(n, "index") || (IS(n, "unary") && EQS(n->s, "*"))) {
    x = eval(n->a);
    if (IS(n, "index")) {
      y = eval(n->b);
      x = binary("+", x, y);
    }
    if (x.t->kind != 'p')
      error("expected pointer");
    return val(x.r, x.t->base);
  } else if (IS(n, "member")) {
    if (EQS(n->s, "."))
      x = place(n->a);
    else {
      x = eval(n->a);
      if (x.t->kind != 'p')
        error("expected pointer");
      x.t = x.t->base;
    }
    s = lookup(x.t->fields, n->b->s);
    if (!s)
      error("unknown member");
    return val(op2(ADD, x.r, imm(s->offset)), s->type);
  }
  error("expected lvalue");
  return num(0);
}
static Value load(Value x) {
  int r;
  if (x.t->kind == 'a')
    return val(x.r, ptr(x.t->base));
  if (x.t->kind == 'f')
    return val(x.r, ptr(x.t));
  if (x.t->kind == 's')
    return x;
  if (wide_real(x.t)) {
    Value copy = location(local("", x.t));
    ins(COPY, copy.r, x.r, imm(8));
    return copy;
  }
  if (!x.t->size)
    error("unsupported aggregate or void value");
  r = regno++;
  if (x.direct)
    ins(MOV, r, x.r, 0);
  else
    ins(LOAD, r, x.r, x.t->size);
  return val(narrow(r, x.t), x.t);
}
static Value store(Value x, Value y) {
  int r;
  if (x.t->kind == 's') {
    if (x.t != y.t)
      error("incompatible struct");
    ins(COPY, x.r, y.r, imm(x.t->size));
    return x;
  }
  if (x.t->kind == 'a' || !x.t->size)
    error("invalid assignment");
  y = convert(y, x.t);
  if (wide_real(x.t)) {
    ins(COPY, x.r, y.r, imm(8));
    return y;
  }
  r = y.r;
  if (x.direct)
    ins(MOV, x.r, r, 0);
  else
    ins(STORE, r, x.r, x.t->size);
  return val(r, x.t);
}
static Value binary(char *s, Value x, Value y) {
  static char *names[] = {"+", "-",  "*",  "/", "%",  "<<", ">>", "&", "|",
                          "^", "==", "!=", "<", "<=", ">",  ">=", NULL};
  static int ops[] = {ADD, SUB, MUL, SDIV, SREM, SHL, SAR, AND,
                      OR,  XOR, EQ,  NE,   SLT,  SLE, SLT, SLE};
  int i, op, u;
  Type *t = &integer;
  for (i = 0; names[i] && !EQS(names[i], s); i++) {
  }
  if (!names[i])
    error("bad operator");
  if (x.t->kind == 'd' || y.t->kind == 'd')
    return real_binary(i, x, y);
  op = ops[i];
  u = binary_unsigned(op, word_unsigned(x.t->uns, x.t->size),
                      word_unsigned(y.t->uns, y.t->size));
  if (op == ADD && y.t->kind == 'p') {
    Value tmp = x;
    x = y;
    y = tmp;
  }
  if (x.t->kind == 'p' && (op == ADD || op == SUB)) {
    if (y.t->kind == 'p' && op == SUB)
      return num(op2(SDIV, op2(SUB, x.r, y.r), imm(x.t->base->size)));
    if (y.t->kind != 'i' || !x.t->base->size)
      error("invalid pointer arithmetic");
    y.r = op2(MUL, y.r, imm(x.t->base->size));
    t = x.t;
  } else if (u || x.t->kind == 'p') {
    if (op == SDIV)
      op = UDIV;
    if (op == SREM)
      op = UREM;
    if (op == SAR)
      op = SHR;
    if (op == SLT)
      op = ULT;
    if (op == SLE)
      op = ULE;
    if (i < 10) {
      t = type('i', 4, NULL);
      t->uns = 1;
    }
  }
  return val(i >= 14 ? op2(op, y.r, x.r) : op2(op, x.r, y.r), t);
}
/* Keep the VM calling convention fixed. A variadic prototype replaces its
   trailing arguments with one pointer to words in the caller's frame. */
static int pack_args(Type *function, int *argv, Type **types, int count) {
  Node *p;
  int fixed = 0, i, base;
  for (p = function->params; p; p = p->next) {
    if (IS(p, "ellipsis")) {
      if (!fixed || fixed > count || fixed >= 128)
        error("bad variadic arguments");
      base = 0;
      if (count > fixed) {
        base = location(local("", type('a', 4 * (count - fixed), &integer))).r;
        for (i = fixed; i < count; i++) {
          if (types[i]->kind == 'd' && types[i]->size == 4)
            argv[i] = convert(val(argv[i], types[i]), real_type(8)).r;
          ins(STORE, argv[i], op2(ADD, base, imm(4 * (i - fixed))), 4);
        }
      }
      argv[fixed] = count > fixed ? base : imm(0);
      return fixed + 1;
    }
    if (fixed < count) {
      Type *from = types[fixed];
      Node *spec = p->a;
      while (spec && !IS(spec, "id")) spec = spec->next;
      if (from->kind == 'd' || has(p->a, "float") || has(p->a, "double") ||
          (spec && lookup(symbols, spec->s) &&
           lookup(symbols, spec->s)->type->kind == 'd')) {
        char *name;
        Type *to = shape(p->b, base_type(p->a), &name);
        if (to->kind == 'd' || from->kind == 'd')
          argv[fixed] = convert(val(argv[fixed], from), to).r;
      }
    }
    fixed++;
  }
  return count;
}
/* Defer the end of the true branch until both types are known. This keeps
   conversions in the selected branch even when optimizing a direct return. */
static Value conditional(Node *n, int returning) {
  char *other = label(), *done = returning ? NULL : label();
  int r = returning ? 0 : regno++;
  Record **split, **end, *second;
  Value x, y;
  Type *common = NULL;

  zero(truth(eval(n->a)), other);
  x = eval(n->b);
  split = tail;
  mark(other);
  y = eval(n->c);
  if (x.t->kind == 'd' || y.t->kind == 'd')
    common = common_real(x.t, y.t);
  if (noemit)
    return val(r, common ? common : x.t);

  second = *split;
  end = tail;
  tail = split;
  if (common) x = convert(x, common);
  if (returning)
    ins(RET, convert(x, ret_type).r, 0, 0);
  else {
    ins(MOV, r, x.r, 0);
    jump(done);
  }
  *tail = second;
  tail = end;
  if (common) y = convert(y, common);
  if (returning)
    ins(RET, convert(y, ret_type).r, 0, 0);
  else {
    ins(MOV, r, y.r, 0);
    mark(done);
  }
  return val(r, x.t);
}

static int va_register;
static char *va_last;
static Value eval(Node *n) {
  Value x, y;
  char *s, *a, *name, op[8];
  int r, i, k, argv[128];
  Type *arg_types[128];
  Type *t;
  Sym *sym;
  Node *p;
  unsigned char buf[LEN];
  Word w;
  if (!n)
    return num(imm(0));
  line_no = n->line;
  s = n->s;
  if (IS(n, "num") || IS(n, "char")) {
    if (IS(n, "num") && real_literal(s)) {
      double d = decimal_literal(s, &t);
      return real_immediate(d, t);
    }
    w = constant(n);
    t = &integer;
    if (IS(n, "num") && (strpbrk(s, "uU") || w > 2147483647UL)) {
      t = type('i', 4, NULL);
      t->uns = 1;
    }
    return val(imm(w), t);
  }
  if (IS(n, "str")) {
    k = decode(s, buf);
    a = label();
    if (!noemit) {
      printf("D %s %d\n", a, k + 1);
      for (i = 0; i < k; i++)
        printf("B %d %u\n", i, (unsigned)buf[i]);
    }
    return val(addr(a, NULL), ptr(&byte));
  }
  if (IS(n, "id") && get(s)->kind == 'e')
    return num(imm(constant(n)));
  if (IS(n, "id") || IS(n, "index") || IS(n, "member"))
    return load(place(n));
  if (IS(n, "offset")) {
    t = base_type(n->a);
    sym = lookup(t->fields, s);
    if (!sym)
      error("unknown member");
    return num(imm(sym->offset));
  }
  if (IS(n, "cast") || IS(n, "size-type")) {
    t = shape(n->b, base_type(n->a), &name);
    if (IS(n, "size-type"))
      return num(imm(t->size));
    x = eval(n->c);
    return convert(x, t);
  }
  if (IS(n, "va-arg")) {
    t = shape(n->c, base_type(n->b), &name);
    if (!wide_real(t) && ((t->kind != 'i' && t->kind != 'p') || t->size != 4))
      error("va_arg requires a promoted word or pointer");
    x = place(n->a);
    y = load(x);
    store(x, num(op2(ADD, y.r, imm(4))));
    if (wide_real(t)) y = load(val(y.r, ptr(t)));
    return load(val(y.r, t));
  }
  if (IS(n, "call")) {
    int native = IS(n->a, "id") && EQS(n->a->s, "__cvm_native");
    p = n->b;
    if (IS(n->a, "id") && EQS(n->a->s, "__cvm_ignore_assert"))
      return num(imm(0));
    if (IS(n->a, "id") && EQS(n->a->s, "__cvm_va_start")) {
      if (!va_last || !p || !p->next || p->next->next ||
          !IS(p->next, "id") || !EQS(va_last, p->next->s))
        error("va_start requires the last named parameter");
      return store(place(p), num(va_register));
    }
    if (IS(n->a, "id") && EQS(n->a->s, "__cvm_va_end")) {
      if (!p || p->next)
        error("expected va_list");
      return store(place(p), num(imm(0)));
    }
    if (native) {
      if (!compact)
        error("native calls require CVM2");
      if (!p)
        error("missing native ID");
      w = constant(p);
      p = p->next;
    }
    k = 0;
    for (; p; p = p->next) {
      if (k >= 128)
        error("too many arguments");
      x = eval(p);
      if (native && x.t->kind != 'i' && x.t->kind != 'p')
        error("expected scalar native argument");
      arg_types[k] = x.t;
      argv[k++] = x.r;
    }
    r = regno++;
    if (native) {
      /* Evaluate nested calls before staging any arguments. */
      for (i = 0; i < k; i++)
        ins(PUSH, argv[i], 0, 0);
      ins(NATIVE, r, w, k);
      t = type('i', 4, NULL);
      t->uns = 1;
      return val(r, t);
    }
    if (IS(n->a, "id")) {
      name = n->a->s;
      sym = lookup(symbols, name);
      if ((!sym || !sym->offset) &&
          (EQS(name, "putchar") || EQS(name, "puts") || EQS(name, "getchar"))) {
        if (k != (!EQS(name, "getchar")))
          error("bad I/O arguments");
        ins(k ? (EQS(name, "puts") ? PUTS : OUT) : IN, r, k ? argv[0] : 0, 0);
        return num(r);
      }
      if (compact && level && sym && sym->label && sym->type->kind == 'f' &&
          sym->type->base->kind != 's' && !wide_real(sym->type->base)) {
        k = pack_args(sym->type, argv, arg_types, k);
        if (k == 1)
          bind_site(emit(CALL1, r, 0, argv[0], sym->label), n->a);
        else {
          for (i = 0; i < k; i++)
            ins(PUSH, argv[i], 0, 0);
          bind_site(emit(CALLD, r, 0, 0, sym->label), n->a);
        }
        return val(r, sym->type->base);
      }
    }
    x = eval(n->a);
    if (x.t->kind != 'p' || x.t->base->kind != 'f')
      error("expected function");
    k = pack_args(x.t->base, argv, arg_types, k);
    if (x.t->base->base->kind == 's' || wide_real(x.t->base->base)) {
      y = location(local("", x.t->base->base));
      ins(PUSH, y.r, 0, 0);
    }
    for (i = 0; i < k; i++)
      ins(PUSH, argv[i], 0, 0);
    ins(CALL, r, x.r, 0);
    return val(r, x.t->base->base);
  }
  if (IS(n, "choose"))
    return conditional(n, 0);
  if (IS(n, "binary")) {
    x = eval(n->a);
    if (EQS(s, "&&") || EQS(s, "||")) {
      a = label();
      r = imm(*s == '|');
      if (*s == '|')
        yes(truth(x), a);
      else
        zero(truth(x), a);
      y = eval(n->b);
      ins(NE, r, truth(y), imm(0));
      mark(a);
      return num(r);
    }
    y = eval(n->b);
    if (EQS(s, ","))
      return y;
    return binary(s, x, y);
  }
  if (IS(n, "assign")) {
    x = place(n->a);
    y = eval(n->b);
    if (!EQS(s, "=")) {
      if (strlen(s) > 3)
        error("bad assignment");
      strcpy(op, s);
      op[strlen(s) - 1] = 0;
      y = binary(op, load(x), y);
    }
    return store(x, y);
  }
  if (IS(n, "unary") || IS(n, "post")) {
    if (EQS(s, "++") || EQS(s, "--")) {
      x = place(n->a);
      y = load(x);
      x = store(x, binary(*s == '+' ? "+" : "-", y, num(imm(1))));
      return IS(n, "post") ? y : x;
    }
    if (EQS(s, "&")) {
      x = place(n->a);
      return val(x.r, ptr(x.t));
    }
    if (EQS(s, "*"))
      return load(place(n));
    if (EQS(s, "sizeof")) {
      if (IS(n->a, "str"))
        return num(imm(decode(n->a->s, buf) + 1));
      if (IS(n->a, "id"))
        return num(imm(get(n->a->s)->type->size));
      i = regno;
      noemit++;
      x = eval(n->a);
      noemit--;
      regno = i;
      return num(imm(x.t->size));
    }
    x = eval(n->a);
    if (*s == '!')
      return num(op2(EQ, truth(x), imm(0)));
    if (x.t->kind == 'd') {
      if (*s == '-') return real_op(FP_NEG, x.t, x.t, x.r, x.r);
      if (*s == '+') return x;
    }
    if (x.t->kind != 'i')
      error("expected integer operand");
    t = word_unsigned(x.t->uns, x.t->size) ? x.t : &integer;
    if (*s == '-')
      return val(op2(SUB, imm(0), x.r), t);
    if (*s == '~')
      return val(op2(XOR, x.r, imm((Word)-1)), t);
    return val(x.r, t);
  }
  error("unsupported expression");
  return num(0);
}
static void stmt(Node *n);
static Sym *local(char *name, Type *t) {
  Sym *s = add(&symbols, name, t, 'l');
  if (!t->size || t->size > (int)MEMORY - frame)
    error("invalid local size");
  frame += (t->size + 3) & ~3;
  s->offset = frame;
  return s;
}
static Value location(Sym *s) {
  int r;
  if (s->kind == 'r') {
    Value v = val(s->offset, s->type);
    v.direct = 1;
    return v;
  }
  r = regno++;
  ins(LOCAL, r, s->offset, 0);
  return val(r, s->type);
}
/* Conservatively exclude every shadow of an address-taken name.
   Only plain, explicitly declared word integers qualify for promotion. */
static void find_addresses(Node *n) {
  for (; n; n = n->next) {
    if (IS(n, "unary") && EQS(n->s, "&") && IS(n->a, "id"))
      add(&addressed, n->a->s, NULL, 'a');
    find_addresses(n->a);
    find_addresses(n->b);
    find_addresses(n->c);
  }
}
static Sym *automatic(char *name, Type *t, Node *specs, Node *init,
                      int incoming) {
  Node *n;
  Sym *s;
  if (level < 2 || t->kind != 'i' || t->size != 4 || IS(init, "list") ||
      has(specs, "volatile") || lookup(addressed, name))
    return local(name, t);
  for (n = specs; n; n = n->next)
    if (IS(n, "id"))
      return local(name, t);
  s = add(&symbols, name, t, 'r');
  s->offset = incoming < 0 ? regno++ : incoming;
  ins(RESIDENT, s->offset, 0, 0);
  return s;
}
static void function(Sym *s, Node *body, Node *identifier) {
  Node *p;
  Sym *saved = symbols, *arg;
  int k = 0, i = 0;
  Type *t;
  char *name;
  Record *enter;
  addressed = NULL;
  if (level >= 2)
    find_addresses(body);
  fn = ++seq;
  frame = 0;
  ret_type = s->type->base;
  if (ret_type->kind == 's' || wide_real(ret_type))
    k = i = 1;
  for (p = s->type->params; p; p = p->next) {

    if (IS(p->b, "empty") && has(p->a, "void"))
      continue;
    k++;
  }
  if (EQS(s->name, "main") &&
      (k || ret_type->kind != 'i' || ret_type->size != 4))
    error("expected int main(void)");
  regno = k;
  bind_site(emit(LABEL, 0, 0, 0, s->label), identifier);
  enter = ins(ENTER, 0, k, 0);
  enter->function = s->name;
  va_last = NULL;
  name = NULL;
  for (p = s->type->params; p; p = p->next) {
    if (IS(p->b, "empty") && has(p->a, "void"))
      continue;
    if (IS(p, "ellipsis")) {
      if (!name)
        error("expected named parameter before ellipsis");
      va_last = name;
      va_register = i;
      break;
    }
    t = shape(p->b, base_type(p->a), &name);
    if (t->kind == 'a')
      t = ptr(t->base);

    arg = automatic(name, t, p->a, NULL, i);
    variable(arg, 'p', i);
    if (arg->kind != 'r')
      store(location(arg), val(i, t));
    i++;
  }
  stmt(body);
  ins(RET, imm(0), 0, 0);
  enter->a = regno;
  enter->c = frame;
  if (level)
    cvm_ir_optimize(enter, regno, compact);
  end_scope(saved);
  symbols = saved;
}
/* Scalar initialization is shared by recursive array and record initializers.
   A negative destination denotes a link-time data object. */
static void initializer(Type *t, Node *n, int dest, int off) {
  Node *v;
  Sym *field, *s;
  int i, k = 0;
  Word w = 0;
  unsigned char bytes[LEN];
  if (t->kind == 'a' && IS(n, "str") && t->base->size == 1) {
    k = decode(n->s, bytes);
    if (k > t->size)
      error("string too long");
    for (i = 0; i < k; i++) {
      if (dest < 0)
        printf("B %d %u\n", off + i, (unsigned)bytes[i]);
      else
        ins(STORE, imm(bytes[i]), op2(ADD, dest, imm(off + i)), 1);
    }
    return;
  }
  if (IS(n, "list")) {
    for (v = n->a; v; v = v->next) {
      if (t->kind == 's') {
        int j = 0;
        for (field = t->fields; field; field = field->next)
          j++;
        if (k >= j)
          error("excess field initializer");
        field = t->fields;
        while (--j > k)
          field = field->next;
        initializer(field->type, v, dest, off + field->offset);
        k++;
      } else if (t->kind == 'a') {
        if (k >= t->size)
          error("excess array initializer");
        initializer(t->base, v, dest, off + k);
        k += t->base->size;
      } else {
        if (k++)
          error("excess scalar initializer");
        initializer(t, v, dest, off);
      }
    }
    return;
  }
  if (dest >= 0) {
    store(val(op2(ADD, dest, imm(off)), t), eval(n));
    return;
  }
  if (t->kind == 'd') {
    real_data(off, as_real(initial_number(n)), t);
    return;
  }
  /* A casted integer zero (including stddef.h NULL) needs no relocation. */
  if (t->kind == 'p' && IS(n, "cast") && IS(n->c, "num") && constant(n->c) == 0)
    n = n->c;
  if (t->kind == 'p' && !IS(n, "num")) {
    if (IS(n, "binary") && EQS(n->s, "+")) {
      w = constant(n->b) * t->base->size;
      n = n->a;
    }
    if (IS(n, "unary") && EQS(n->s, "&"))
      n = n->a;
    if (IS(n, "str") && n->a) {
      printf("W %d %lu %s\n", off, (unsigned long)w, n->a->s);
      return;
    }
    if (!IS(n, "id"))
      error("unsupported pointer initializer");
    s = get(n->s);
    if (!s->label)
      error("invalid static address");
    write_site(n);
    printf("W %d %lu %s\n", off, (unsigned long)w, s->label);
    return;
  }
  if (t->kind == 's' || t->kind == 'a')
    error("expected aggregate initializer");
  w = constant(n);
  for (i = 0; i < t->size; i++) {
    printf("B %d %u\n", off + i, (unsigned)(w & 255));
    w >>= 8;
  }
}
static void string_objects(Node *n) {
  int i, k;
  unsigned char bytes[LEN];
  char *name;
  for (; n; n = n->next) {
    if (IS(n, "str")) {
      name = label();
      k = decode(n->s, bytes);
      n->a = alloc_zero(sizeof(Node));
      n->a->s = name;
      printf("D %s %d\n", name, k + 1);
      for (i = 0; i < k; i++)
        printf("B %d %u\n", i, (unsigned)bytes[i]);
    } else
      string_objects(n->a);
  }
}
static void declaration(Node *n, int global) {
  Type *base = base_type(n->a), *t;
  int st = has(n->a, "static"), ext = has(n->a, "extern"),
      td = has(n->a, "typedef");
  Node *p, *init, *v;
  char *name;
  Sym *s, *old;
  Value x;
  unsigned char buf[LEN];
  for (p = n->b; p; p = p->next) {
    Node *identifier = p->a;
    while (identifier && !IS(identifier, "id"))
      identifier = identifier->a;
    t = shape(p->a, base, &name);
    init = p->b;
    if (t->kind == 'a' && !t->size && init) {
      if (IS(init, "str"))
        t->size = decode(init->s, buf) + 1;
      else if (IS(init, "list"))
        for (v = init->a; v; v = v->next) {
          if (t->size > (int)MEMORY - t->base->size)
            error("array too large");
          t->size += t->base->size;
        }
    }
    if (warn_shadow && !global && !ext && !td && t->kind != 'f' && *name &&
        lookup(symbols, name)) {
      fprintf(
          stderr,
          "%s:%d: %s: declaration of '%s' shadows another name [-Wshadow]\n",
          n->file ? n->file : "input", n->file ? n->source_line : n->line,
          warnings_fatal ? "error" : "warning", name);
      if (warnings_fatal)
        exit(1);
    }
    if (td) {
      add(&symbols, name, t, 't');
      continue;
    }
    if (n->c && t->kind != 'f')
      error("expected function definition");
    if (t->kind == 'f' || global || st || ext) {
      old = lookup(symbols, name);
      s = add(&symbols, name, t, 'g');
      s->label = old && old->label && global ? old->label : st ? label() : name;
      if (t->kind == 'f') {
        if (n->c) {
          s->offset = 1;
          function(s, n->c, identifier);
        }
        continue;
      }
      if (ext && !init)
        continue;
      if (!t->size)
        error("incomplete object");
      if (init)
        string_objects(init);
      write_site(identifier);
      printf("D %s %d\n", s->label, t->size);
      variable(s, global ? (st ? 's' : 'g') : 'b', 0);
      if (init)
        initializer(t, init, -1, 0);
    } else {
      s = automatic(name, t, n->a, init, -1);
      variable(s, 'l', 0);
      if (!init)
        continue;
      x = location(s);
      if (x.direct) {
        store(x, eval(init));
        continue;
      }
      if (IS(init, "list") || t->kind == 'a')
        ins(FILL, x.r, imm(0), imm(t->size));
      initializer(t, init, x.r, 0);
    }
  }
}
/* Switch dispatch follows its body, so cases can appear inside nested
 * statements. */
typedef struct Case Case;
struct Case {
  Node *value;
  char *target;
  Case *next;
};
static Case **cases;
static void scalar_return(Node *n) {
  if (level && IS(n, "choose")) {
    conditional(n, 1);
  } else {
    Value result = convert(eval(n), ret_type);
    ins(RET, result.r, 0, 0);
  }
}
static void statement(Node *n);
static void stmt(Node *n) {
  Node *saved = source;
  source = n;
  statement(n);
  source = saved;
}
static void statement(Node *n) {
  Node *p;
  Sym *saved;
  char *a, *b, *oldb = brk, *oldc = cont, *def = NULL;
  Case **outer = cases, *head = NULL, *c;
  int r;
  if (!n)
    return;
  line_no = n->line;
  if (IS(n, "block")) {
    saved = symbols;
    for (p = n->a; p; p = p->next)
      stmt(p);
    end_scope(saved);
    symbols = saved;
  } else if (IS(n, "decl"))
    declaration(n, 0);
  else if (IS(n, "eval")) {
    if (n->a)
      eval(n->a);
  } else if (IS(n, "return")) {
    if (!n->a && ret_type->kind != 'v')
      error("missing return value");
    if (ret_type->kind == 's' || wide_real(ret_type)) {
      store(val(0, ret_type), eval(n->a));
      ins(RET, 0, 0, 0);
    } else {
      scalar_return(n->a);
    }
  } else if (IS(n, "if")) {
    a = label();
    b = label();
    zero(truth(eval(n->a)), a);
    stmt(n->b);
    jump(b);
    mark(a);
    stmt(n->c);
    mark(b);
  } else if (IS(n, "break"))
    jump(brk);
  else if (IS(n, "continue"))
    jump(cont);
  else if (IS(n, "goto"))
    bind_site(emit(JMP, 0, 0, 0, userlabel(n->s)), n->b);
  else if (IS(n, "label")) {
    bind_site(emit(LABEL, 0, 0, 0, userlabel(n->s)), n);
    stmt(n->a);
  } else if (IS(n, "switch")) {
    {
      Value key = eval(n->a);
      if (key.t->kind == 'd') error("expected integer switch");
      r = key.r;
    }
    cases = &head;
    a = label();
    brk = label();
    jump(a);
    stmt(n->b);
    jump(brk);
    mark(a);
    for (c = head; c; c = c->next) {
      if (c->value)
        yes(op2(EQ, r, imm(constant(c->value))), c->target);
      else {
        if (def)
          error("duplicate default");
        def = c->target;
      }
    }
    if (def)
      jump(def);
    mark(brk);
    cases = outer;
    brk = oldb;
  } else if (IS(n, "case") || IS(n, "default")) {
    if (!cases)
      error("case outside switch");
    c = alloc_zero(sizeof *c);
    c->value = n->a;
    c->target = label();
    c->next = *cases;
    *cases = c;
    mark(c->target);
    stmt(n->b);
  } else if (IS(n, "while") || IS(n, "for") || IS(n, "do")) {
    a = label();
    brk = label();
    cont = label();
    if (IS(n, "for") && n->a)
      eval(n->a);
    mark(a);
    if (IS(n, "for")) {
      if (n->b)
        zero(truth(eval(n->b)), brk);
      stmt(n->c->b);
      mark(cont);
      if (n->c->a)
        eval(n->c->a);
      jump(a);
    } else if (IS(n, "do")) {
      stmt(n->b);
      mark(cont);
      yes(truth(eval(n->a)), a);
    } else {
      zero(truth(eval(n->a)), brk);
      stmt(n->b);
      mark(cont);
      jump(a);
    }
    mark(brk);
    brk = oldb;
    cont = oldc;
  } else
    error("unsupported statement");
}
int main(int argc, char **argv) {
  char buf[32];
  Node *n;
  int i;
  if (version_requested(argc, argv))
    return 0;
  for (i = 1; i < argc; i++) {
    if (EQS(argv[i], "-Wshadow") || EQS(argv[i], "-Wall"))
      warn_shadow = 1;
    else if (EQS(argv[i], "-Werror"))
      warnings_fatal = 1;
    else if (EQS(argv[i], "-g"))
      debug = 1;
    else if (EQS(argv[i], "-O0") || EQS(argv[i], "-O1") || EQS(argv[i], "-O2"))
      level = argv[i][2] - '0';
    else if (EQS(argv[i], "-mcvm1") || EQS(argv[i], "-mcvm2"))
      compact = EQS(argv[i], "-mcvm2");
    else
      error("usage: cvmgen [-g] [-Wshadow] [-Werror] [-O0|-O1|-O2] [-mcvm1|-mcvm2]");
  }
  if (debug && level > 1)
    error("-g requires -O0 or -O1");
  if (!fgets(buf, sizeof buf, stdin) || !EQS(buf, "CAST1\n"))
    error("bad tree header");
  n = read_tree();
  puts(compact ? "CVO2" : "CVO1");
  for (; n; n = n->next) {
    line_no = n->line;
    if (!IS(n, "decl"))
      error("expected declaration");
    source = n;
    declaration(n, 1);
  }
  return cvm_ir_write(stdout, first, debug);
}

/** @file
 * @brief Lower floating expressions to the optional CVM2 numeric service.
 * A binary32 value is a register word. A binary64 rvalue is a pointer to
 * an immutable snapshot in the caller's frame or the initial data segment.
 */
#ifndef CVM_GEN_FLOAT_H
#define CVM_GEN_FLOAT_H
#include "alu.h"
#include "cvm_devices.h"
#include "fp_ops.h"

static int real_literal(const char *s) {
  if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X'))
    return 0;
  return strpbrk(s, ".eE") != NULL;
}

static double decimal_literal(char *s, Type **out) {
  char *end;
  double d;
  errno = 0;
  d = strtod(s, &end);
  if (end == s || (*end && (!strchr("fFlL", *end) || end[1])) ||
      (errno == ERANGE && (d > DBL_MAX || d < -DBL_MAX)))
    error("invalid floating literal");
  *out = real_type(*end == 'f' || *end == 'F' ? 4 : 8);
  if ((*out)->size == 4 && d > FLT_MAX)
    error("float literal out of range");
  return (*out)->size == 4 ? (double)(float)d : d;
}

static void real_data(int offset, double value, Type *type) {
  unsigned char bytes[8];
  int i;
  if (type->size == 4) {
    float single = (float)value;
    fp_bytes(bytes, &single, 4);
  } else
    fp_bytes(bytes, &value, 8);
  for (i = 0; i < type->size; ++i)
    printf("B %d %u\n", offset + i, (unsigned)bytes[i]);
}

static Value real_immediate(double value, Type *type) {
  if (type->size == 4) {
    float single = (float)value;
    Word bits;
    memcpy(&bits, &single, 4);
    return val(imm(bits), type);
  } else {
    char *name = label();
    if (!noemit) {
      printf("D %s 8\n", name);
      real_data(0, value, type);
    }
    return val(addr(name, NULL), type);
  }
}

/* Preserve the type at every step of a static initializer. Integers use
   the same 32-bit ALU as executable expressions until promoted. */
typedef struct {
  int width, uns;
  Word bits;
  double real;
} InitialNumber;

static double as_real(InitialNumber x) {
  if (x.width)
    return x.real;
  if (!x.uns && (x.bits & SIGN))
    return -(double)(0u - x.bits);
  return (double)x.bits;
}

static InitialNumber initial_number(Node *n) {
  InitialNumber x = {0, 0, 0, 0}, y;
  int op;
  Type *t;
  char *name;
  double a, b;
  if (IS(n, "num") && real_literal(n->s)) {
    x.real = decimal_literal(n->s, &t);
    x.width = t->size;
  } else if (IS(n, "cast")) {
    t = shape(n->b, base_type(n->a), &name);
    if (t->kind != 'd')
      error("expected floating initializer cast");
    x = initial_number(n->c);
    x.real = as_real(x);
    x.width = t->size;
    if (x.width == 4)
      x.real = (float)x.real;
  } else if (IS(n, "unary") && (EQS(n->s, "-") || EQS(n->s, "+"))) {
    x = initial_number(n->a);
    if (EQS(n->s, "-")) {
      if (x.width)
        x.real = -x.real;
      else
        x.bits = 0u - x.bits;
    }
  } else if (IS(n, "binary")) {
    x = initial_number(n->a);
    y = initial_number(n->b);
    if (EQS(n->s, "+"))
      op = ADD;
    else if (EQS(n->s, "-"))
      op = SUB;
    else if (EQS(n->s, "*"))
      op = MUL;
    else if (EQS(n->s, "/"))
      op = x.uns || y.uns ? UDIV : SDIV;
    else {
      error("invalid floating initializer");
      return x;
    }
    if (!x.width && !y.width) {
      if (arithmetic_error(op, y.bits))
        error("invalid integer initializer");
      x.bits = calculate(op, x.bits, y.bits);
      x.uns |= y.uns;
      return x;
    }
    a = as_real(x);
    b = as_real(y);
    if (y.width > x.width)
      x.width = y.width;
    if (x.width == 4) {
      a = (float)a;
      b = (float)b;
    }
    if (op == ADD)
      x.real = a + b;
    else if (op == SUB)
      x.real = a - b;
    else if (op == MUL)
      x.real = a * b;
    else
      x.real = a / b;
    if (x.width == 4)
      x.real = (float)x.real;
  } else {
    x.bits = constant(n);
    x.uns = IS(n, "num") && (strpbrk(n->s, "uU") || x.bits > 2147483647UL);
  }
  return x;
}

static int wide_real(Type *t) { return t->kind == 'd' && t->size == 8; }

static Value real_op(int op, Type *format, Type *out, int a, int b) {
  int r = regno++;
  int code = imm(op | (wide_real(format) ? FP_DOUBLE : 0));
  int dest = wide_real(out) ? location(local("", out)).r : imm(0);
  ins(PUSH, code, 0, 0);
  ins(PUSH, a, 0, 0);
  ins(PUSH, b, 0, 0);
  ins(PUSH, dest, 0, 0);
  ins(NATIVE, r, CVM_FLOAT_OP, 4);
  return val(r, out);
}

static Value convert(Value x, Type *to) {
  Type *from = x.t;
  if (to->kind == 'd') {
    if (from->kind == 'd') {
      if (from->size == to->size)
        return x;
      return real_op(FP_CHANGE, from, to, x.r, x.r);
    }
    if (from->kind != 'i')
      error("expected numeric operand");
    return real_op(word_unsigned(from->uns, from->size) ? FP_UNSIGNED
                                                        : FP_SIGNED,
                   to, to, x.r, x.r);
  }
  if (from->kind == 'd' && to->kind != 'v') {
    if (to->kind != 'i')
      error("invalid floating conversion");
    x = real_op(to->uns ? FP_TO_UINT : FP_TO_INT, from, to, x.r, x.r);
  }
  return val(narrow(x.r, to), to);
}

static int truth(Value x) {
  if (x.t->kind != 'd')
    return x.r;
  return real_op(FP_NE, x.t, &integer, x.r, real_immediate(0, x.t).r).r;
}

static Type *common_real(Type *x, Type *y) {
  return real_type(wide_real(x) || wide_real(y) ? 8 : 4);
}

static Value real_binary(int index, Value x, Value y) {
  Type *format = common_real(x.t, y.t);
  int op;
  if (index < 4)
    op = FP_ADD + index;
  else if (index >= 10)
    op = FP_EQ + index - 10;
  else {
    error("invalid floating operator");
    return num(0);
  }
  x = convert(x, format);
  y = convert(y, format);
  return real_op(op, format, index < 4 ? format : &integer, x.r, y.r);
}
#endif

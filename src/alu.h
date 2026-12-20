#ifndef CVM_ALU_H
#define CVM_ALU_H
#include "cvm.h"
#include "isa.h"
#define SIGN 0x80000000u
/* Both the compiler and the interpreter use the same 32-bit semantics.
   Check the operands before evaluating a division or shift. */
static const char *arithmetic_error(Word op, Word y) {
  if (op >= SHL && op <= SAR && y >= 32)
    return "invalid shift";
  if (op >= UDIV && op <= SREM && !y)
    return "division by zero";
  return NULL;
}
static Word calculate(Word op, Word x, Word y) {
  switch (op) {
  case ADD:
    return x + y;
  case SUB:
    return x - y;
  case MUL:
    return x * y;
  case AND:
    return x & y;
  case OR:
    return x | y;
  case XOR:
    return x ^ y;
  case EQ:
    return x == y;
  case NE:
    return x != y;
  case ULT:
    return x < y;
  case ULE:
    return x <= y;
  case SLT:
    return (x ^ SIGN) < (y ^ SIGN);
  case SLE:
    return (x ^ SIGN) <= (y ^ SIGN);
  case SHL:
  case SHR:
  case SAR:

    if (op == SHL)
      return x << y;
    if (op == SHR || x < 0x80000000u)
      return x >> y;
    return ~(~x >> y);
  default:

    if (op == UDIV)
      return x / y;
    if (op == UREM)
      return x % y;
    {
      Word ax = x & SIGN ? 0u - x : x, ay = y & SIGN ? 0u - y : y;
      Word r = op == SDIV ? ax / ay : ax % ay;
      return ((op == SDIV ? x ^ y : x) & SIGN) ? 0u - r : r;
    }
  }
}

#endif

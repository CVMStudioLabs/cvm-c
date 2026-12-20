#ifndef CVM_PROMOTE_H
#define CVM_PROMOTE_H
#include "isa.h"
/* All CVM char and short values fit in int. Shifts promote each operand
   independently, so the right operand never changes the result type. */
static int word_unsigned(int uns, unsigned long size) {
  return uns && size == 4;
}
static int binary_unsigned(int op, int left, int right) {
  return left || (op != SHL && op != SAR && op != SHR && right);
}
#endif

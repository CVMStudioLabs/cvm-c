/** @file
 * @brief Byte order boundary for IEEE guest values. No aliasing or alignment
 * assumptions about guest memory.
 */
#ifndef CVM_FP_BITS_H
#define CVM_FP_BITS_H
#include "cvm.h"
#include <float.h>

static int fp_supported(void) {
  return FLT_RADIX == 2 && FLT_MANT_DIG == 24 && FLT_MAX_EXP == 128 &&
         DBL_MANT_DIG == 53 && DBL_MAX_EXP == 1024 && sizeof(float) == 4 &&
         sizeof(double) == 8;
}

/* The same permutation converts host bytes to guest bytes and back. */
static void fp_bytes(void *dest, const void *source, int size) {
  const Word one = 1;
  unsigned char *d = dest;
  const unsigned char *s = source;
  int i;
  for (i = 0; i < size; i++)
    d[i] = s[*(const unsigned char *)&one ? i : size - 1 - i];
}
#endif

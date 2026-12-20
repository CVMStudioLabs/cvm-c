#ifndef COMMON_H
#define COMMON_H
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define LEN 512
#define EQS(a, b) (strcmp((a), (b)) == 0)
static int line_no;
static void error(const char *s) {
  fprintf(stderr, "line %d: %s\n", line_no, s);
  exit(1);
}
#ifndef SCAN_ONLY
static void *alloc_zero(size_t n) {
  void *p = calloc(1, n);
  if (!p)
    error("out of memory");
  return p;
}
static char *dupstr(const char *s) {
  return strcpy((char *)alloc_zero(strlen(s) + 1), s);
}
#endif
#endif

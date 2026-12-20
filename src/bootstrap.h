/** @file
 * @brief Adapt the scanner's line and token streams to the guest console. */
#include <ctype.h>
#include <stdio.h>
#include <string.h>
#define LEN 512
typedef int FILE;
#define stdin NULL
#define stdout NULL
static int line_no, failed;
static int EQS(const char *a, const char *b) { return !strcmp(a, b); }
static void error(const char *s) {
  failed = 1;
  puts(s);
}
static int ferror(FILE *stream) { return failed; }
static char *fgets(char *line, int len, FILE *stream) {
  int i = 0, c;
  if (failed)
    return NULL;
  while (i < len - 1) {
    c = getchar();
    if (c == EOF)
      break;
    line[i++] = c;
    if (c == '\n')
      break;
  }
  line[i] = 0;
  if (i)
    return line;
  return NULL;
}
static void decimal(int x) {
  if (x >= 10)
    decimal(x / 10);
  putchar('0' + x % 10);
}
static void emit_token(int row, int col, const char *kind, const char *token) {
  if (failed)
    return;
  decimal(row);
  putchar(':');
  decimal(col);
  putchar(' ');
  while (*kind)
    putchar(*kind++);
  putchar(' ');
  puts(token);
}

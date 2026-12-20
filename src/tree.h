#include "common.h"
typedef struct Node Node;
struct Node {
  char *kind, *s;
  int line;
  /* Original token or statement location, also used by debug builds. */
  char *file;
  int source_line, column;
  Node *a, *b, *c, *next;
};
#define IS(n, k) ((n) != NULL && EQS((n)->kind, (k)))

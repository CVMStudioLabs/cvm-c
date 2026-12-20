/** @file
 * @brief Classify C89 tokens from the preprocessed input stream.
 */
#define SCAN_ONLY
#include "lex.h"
static const char *kind(char *s) {
  static const char *words[] = {
      "auto",     "break",  "case",    "char",   "const",    "continue",
      "default",  "do",     "double",  "else",   "enum",     "extern",
      "float",    "for",    "goto",    "if",     "int",      "long",
      "register", "return", "short",   "signed", "sizeof",   "static",
      "struct",   "switch", "typedef", "union",  "unsigned", "void",
      "volatile", "while",  NULL};
  int i;
  for (i = 0; words[i]; i++)
    if (EQS(words[i], s))
      return "kw";
  if (*s == 'L' && s[1]) {
    if (s[1] == '"' || s[1] == '\'')
      s++;
  }
  if (*s == '"')
    return "str";
  if (*s == '\'')
    return "char";
  if (isalpha((unsigned char)*s) || *s == '_')
    return "id";
  if (isdigit((unsigned char)*s) || (*s == '.' && isdigit((unsigned char)s[1])))
    return "num";
  if (!strchr("[](){}.&*+-~!/%<>^|?:;=,", *s))
    error("invalid character");
  return "op";
}
#ifndef CVM_BOOTSTRAP
#include "tool_version.h"
static void emit_token(int row, int col, const char *kind, const char *token) {
  printf("%d:%d %s %s\n", row, col, kind, token);
}
int main(int argc, char **argv) {
#else
int main(void) {
#endif
  char line[8192], s[LEN], *p;
#ifndef CVM_BOOTSTRAP
  if (version_requested(argc, argv))
    return 0;
#endif
  while (read_line(stdin, line)) {
    p = line;
    while ((p = lex(p, s)) != NULL) {
      size_t start = (size_t)(p - line) - strlen(s);
      emit_token(physical_line[start], physical_column[start], kind(s), s);
    }
  }
  if (comment)
    error("unterminated comment");
  return ferror(stdout) != 0;
}

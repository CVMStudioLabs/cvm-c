#ifndef CVM_FP_OPS_H
#define CVM_FP_OPS_H
/* Low byte selects the operation, bit 8 selects binary64 operands. */
enum {
  FP_ADD,
  FP_SUB,
  FP_MUL,
  FP_DIV,
  FP_NEG,
  FP_EQ,
  FP_NE,
  FP_LT,
  FP_LE,
  FP_GT,
  FP_GE,
  FP_SIGNED,
  FP_UNSIGNED,
  FP_TO_INT,
  FP_TO_UINT,
  FP_CHANGE,
  FP_DOUBLE = 256
};
#endif

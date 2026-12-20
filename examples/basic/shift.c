/** @file C helper for the integer BASIC interoperability example. */
int twice(int n);

/** Call a BASIC function and use its integer result in C. */
int shift(int n) { return n + twice(1); }

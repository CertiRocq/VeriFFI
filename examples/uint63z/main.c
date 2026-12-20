#include <stdio.h>
#include <stdlib.h>
#include <gc_stack.h>
#include "glue.h"

extern value body(struct thread_info *);

static unsigned long long positive_to_ull(value v) {
  switch (get_Corelib_Numbers_BinNums_positive_tag(v)) {
    case 0: return 2 * positive_to_ull(get_args(v)[0]) + 1; /* xI */
    case 1: return 2 * positive_to_ull(get_args(v)[0]);     /* xO */
    default: return 1;                                      /* xH */
  }
}

static void print_Z(value v) {
  switch (get_Corelib_Numbers_BinNums_Z_tag(v)) {
    case 0: printf("0"); break;
    case 1: printf("%llu", positive_to_ull(get_args(v)[0])); break;
    default: printf("-%llu", positive_to_ull(get_args(v)[0])); break;
  }
}

int main(int argc, char *argv[]) {
  struct thread_info* tinfo;

  tinfo = make_tinfo();
  value tmp = body(tinfo);

  print_Z(tmp);
  puts("");
  return 0;
}

#include <stdio.h>
#include <stdlib.h>
#include <gc_stack.h>
#include "glue.h"

extern int is_ptr(value);

extern value body(struct thread_info *);

static void print_nat(value v) {
  unsigned long long n = 0;
  while (is_ptr(v)) { /* S */
    n++;
    v = get_args(v)[0];
  }
  printf("%llu", n);
}

int main(int argc, char *argv[]) {
  struct thread_info* tinfo;

  tinfo = make_tinfo();
  value tmp = body(tinfo);

  print_nat(tmp);
  puts("");
  return 0;
}

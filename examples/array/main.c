#include <stdio.h>
#include <stdlib.h>
#include <gc_stack.h>
#include "glue.h"

extern value body(struct thread_info *);

static void print_nat(value v) {
  unsigned long long n = 0;
  while (get_Corelib_Init_Datatypes_nat_tag(v) == 1) {
    n++;
    v = get_args(v)[0];
  }
  printf("%llu", n);
}

static void print_option_nat(value v) {
  if (get_Corelib_Init_Datatypes_option_tag(v) == 0) {
    printf("Some ");
    print_nat(get_args(v)[0]);
  } else {
    printf("None");
  }
}

int main(int argc, char *argv[]) {
  struct thread_info* tinfo;

  tinfo = make_tinfo();
  value tmp = body(tinfo);

  print_option_nat(tmp);

  puts("");
  return 0;
}

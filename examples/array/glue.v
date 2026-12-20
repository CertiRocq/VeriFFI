From Coq Require Import String List ZArith.
From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.
Import Clightdefs.ClightNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope clight_scope.

Module Info.
  Definition version := "3.17".
  Definition build_number := "".
  Definition build_tag := "".
  Definition build_branch := "".
  Definition arch := "aarch64".
  Definition model := "default".
  Definition abi := "apple".
  Definition bitsize := 64.
  Definition big_endian := false.
  Definition source_file := "examples/array/glue.c".
  Definition normalized := true.
End Info.

Definition __arg : ident := $"$arg".
Definition __arg0 : ident := $"$arg0".
Definition __arg1 : ident := $"$arg1".
Definition __arg2 : ident := $"$arg2".
Definition __arg3 : ident := $"$arg3".
Definition __argv : ident := $"$argv".
Definition __b : ident := $"$b".
Definition __clo : ident := $"$clo".
Definition __envi : ident := $"$envi".
Definition __f : ident := $"$f".
Definition __t : ident := $"$t".
Definition __tinfo : ident := $"$tinfo".
Definition __tmp : ident := $"$tmp".
Definition __v : ident := $"$v".
Definition ___builtin_annot : ident := $"__builtin_annot".
Definition ___builtin_annot_intval : ident := $"__builtin_annot_intval".
Definition ___builtin_bswap : ident := $"__builtin_bswap".
Definition ___builtin_bswap16 : ident := $"__builtin_bswap16".
Definition ___builtin_bswap32 : ident := $"__builtin_bswap32".
Definition ___builtin_bswap64 : ident := $"__builtin_bswap64".
Definition ___builtin_cls : ident := $"__builtin_cls".
Definition ___builtin_clsl : ident := $"__builtin_clsl".
Definition ___builtin_clsll : ident := $"__builtin_clsll".
Definition ___builtin_clz : ident := $"__builtin_clz".
Definition ___builtin_clzl : ident := $"__builtin_clzl".
Definition ___builtin_clzll : ident := $"__builtin_clzll".
Definition ___builtin_ctz : ident := $"__builtin_ctz".
Definition ___builtin_ctzl : ident := $"__builtin_ctzl".
Definition ___builtin_ctzll : ident := $"__builtin_ctzll".
Definition ___builtin_debug : ident := $"__builtin_debug".
Definition ___builtin_expect : ident := $"__builtin_expect".
Definition ___builtin_fabs : ident := $"__builtin_fabs".
Definition ___builtin_fabsf : ident := $"__builtin_fabsf".
Definition ___builtin_fmadd : ident := $"__builtin_fmadd".
Definition ___builtin_fmax : ident := $"__builtin_fmax".
Definition ___builtin_fmin : ident := $"__builtin_fmin".
Definition ___builtin_fmsub : ident := $"__builtin_fmsub".
Definition ___builtin_fnmadd : ident := $"__builtin_fnmadd".
Definition ___builtin_fnmsub : ident := $"__builtin_fnmsub".
Definition ___builtin_fsqrt : ident := $"__builtin_fsqrt".
Definition ___builtin_membar : ident := $"__builtin_membar".
Definition ___builtin_memcpy_aligned : ident := $"__builtin_memcpy_aligned".
Definition ___builtin_sel : ident := $"__builtin_sel".
Definition ___builtin_sqrt : ident := $"__builtin_sqrt".
Definition ___builtin_unreachable : ident := $"__builtin_unreachable".
Definition ___builtin_va_arg : ident := $"__builtin_va_arg".
Definition ___builtin_va_copy : ident := $"__builtin_va_copy".
Definition ___builtin_va_end : ident := $"__builtin_va_end".
Definition ___builtin_va_start : ident := $"__builtin_va_start".
Definition ___compcert_i64_dtos : ident := $"__compcert_i64_dtos".
Definition ___compcert_i64_dtou : ident := $"__compcert_i64_dtou".
Definition ___compcert_i64_sar : ident := $"__compcert_i64_sar".
Definition ___compcert_i64_sdiv : ident := $"__compcert_i64_sdiv".
Definition ___compcert_i64_shl : ident := $"__compcert_i64_shl".
Definition ___compcert_i64_shr : ident := $"__compcert_i64_shr".
Definition ___compcert_i64_smod : ident := $"__compcert_i64_smod".
Definition ___compcert_i64_smulh : ident := $"__compcert_i64_smulh".
Definition ___compcert_i64_stod : ident := $"__compcert_i64_stod".
Definition ___compcert_i64_stof : ident := $"__compcert_i64_stof".
Definition ___compcert_i64_udiv : ident := $"__compcert_i64_udiv".
Definition ___compcert_i64_umod : ident := $"__compcert_i64_umod".
Definition ___compcert_i64_umulh : ident := $"__compcert_i64_umulh".
Definition ___compcert_i64_utod : ident := $"__compcert_i64_utod".
Definition ___compcert_i64_utof : ident := $"__compcert_i64_utof".
Definition ___compcert_va_composite : ident := $"__compcert_va_composite".
Definition ___compcert_va_float64 : ident := $"__compcert_va_float64".
Definition ___compcert_va_int32 : ident := $"__compcert_va_int32".
Definition ___compcert_va_int64 : ident := $"__compcert_va_int64".
Definition _alloc : ident := $"alloc".
Definition _alloc_make_Corelib_Init_Datatypes_nat_S : ident := $"alloc_make_Corelib_Init_Datatypes_nat_S".
Definition _alloc_make_Corelib_Init_Datatypes_option_Some : ident := $"alloc_make_Corelib_Init_Datatypes_option_Some".
Definition _alloc_make_VeriFFI_examples_array_prog_C_MI_bindI : ident := $"alloc_make_VeriFFI_examples_array_prog_C_MI_bindI".
Definition _alloc_make_VeriFFI_examples_array_prog_C_MI_getI : ident := $"alloc_make_VeriFFI_examples_array_prog_C_MI_getI".
Definition _alloc_make_VeriFFI_examples_array_prog_C_MI_pureI : ident := $"alloc_make_VeriFFI_examples_array_prog_C_MI_pureI".
Definition _alloc_make_VeriFFI_examples_array_prog_C_MI_setI : ident := $"alloc_make_VeriFFI_examples_array_prog_C_MI_setI".
Definition _args : ident := $"args".
Definition _call : ident := $"call".
Definition _closure : ident := $"closure".
Definition _env : ident := $"env".
Definition _fp : ident := $"fp".
Definition _func : ident := $"func".
Definition _get_Corelib_Init_Datatypes_nat_tag : ident := $"get_Corelib_Init_Datatypes_nat_tag".
Definition _get_Corelib_Init_Datatypes_option_tag : ident := $"get_Corelib_Init_Datatypes_option_tag".
Definition _get_Corelib_Init_Datatypes_unit_tag : ident := $"get_Corelib_Init_Datatypes_unit_tag".
Definition _get_VeriFFI_examples_array_prog_C_MI_tag : ident := $"get_VeriFFI_examples_array_prog_C_MI_tag".
Definition _get_args : ident := $"get_args".
Definition _get_boxed_ordinal : ident := $"get_boxed_ordinal".
Definition _get_unboxed_ordinal : ident := $"get_unboxed_ordinal".
Definition _heap : ident := $"heap".
Definition _is_ptr : ident := $"is_ptr".
Definition _limit : ident := $"limit".
Definition _main : ident := $"main".
Definition _make_Corelib_Init_Datatypes_nat_O : ident := $"make_Corelib_Init_Datatypes_nat_O".
Definition _make_Corelib_Init_Datatypes_nat_S : ident := $"make_Corelib_Init_Datatypes_nat_S".
Definition _make_Corelib_Init_Datatypes_option_None : ident := $"make_Corelib_Init_Datatypes_option_None".
Definition _make_Corelib_Init_Datatypes_option_Some : ident := $"make_Corelib_Init_Datatypes_option_Some".
Definition _make_Corelib_Init_Datatypes_unit_tt : ident := $"make_Corelib_Init_Datatypes_unit_tt".
Definition _make_VeriFFI_examples_array_prog_C_MI_bindI : ident := $"make_VeriFFI_examples_array_prog_C_MI_bindI".
Definition _make_VeriFFI_examples_array_prog_C_MI_getI : ident := $"make_VeriFFI_examples_array_prog_C_MI_getI".
Definition _make_VeriFFI_examples_array_prog_C_MI_pureI : ident := $"make_VeriFFI_examples_array_prog_C_MI_pureI".
Definition _make_VeriFFI_examples_array_prog_C_MI_setI : ident := $"make_VeriFFI_examples_array_prog_C_MI_setI".
Definition _nalloc : ident := $"nalloc".
Definition _next : ident := $"next".
Definition _odata : ident := $"odata".
Definition _prev : ident := $"prev".
Definition _rem_limit : ident := $"rem_limit".
Definition _root : ident := $"root".
Definition _space : ident := $"space".
Definition _spaces : ident := $"spaces".
Definition _stack_frame : ident := $"stack_frame".
Definition _start : ident := $"start".
Definition _thread_info : ident := $"thread_info".
Definition _t'1 : ident := 128%positive.
Definition _t'2 : ident := 129%positive.
Definition _t'3 : ident := 130%positive.

Definition f_get_unboxed_ordinal := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ebinop Oshr
                 (Ecast (Etempvar __v (talignas 3%N (tptr tvoid))) tulong)
                 (Econst_long (Int64.repr 1) tlong) tulong)))
|}.

Definition f_get_boxed_ordinal := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Sset _t'1
    (Ederef
      (Ebinop Oadd
        (Ecast (Etempvar __v (talignas 3%N (tptr tvoid))) (tptr tulong))
        (Eunop Oneg (Econst_long (Int64.repr 1) tlong) tlong) (tptr tulong))
      tulong))
  (Sreturn (Some (Ebinop Oand (Ecast (Etempvar _t'1 tulong) tulong)
                   (Econst_long (Int64.repr 255) tlong) tulong))))
|}.

Definition f_get_args := {|
  fn_return := (tptr (talignas 3%N (tptr tvoid)));
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Etempvar __v (talignas 3%N (tptr tvoid)))
                 (tptr (talignas 3%N (tptr tvoid))))))
|}.

Definition f_make_Corelib_Init_Datatypes_option_Some := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__arg0, (talignas 3%N (tptr tvoid))) ::
                (__argv, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
        (Econst_long (Int64.repr 0) tlong)
        (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
    (Ecast (Econst_long (Int64.repr 1024) tlong) (talignas 3%N (tptr tvoid))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 1) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
    (Sreturn (Some (Ecast
                     (Ebinop Oadd
                       (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                       (Econst_long (Int64.repr 1) tlong)
                       (tptr (talignas 3%N (tptr tvoid))))
                     (talignas 3%N (tptr tvoid)))))))
|}.

Definition f_alloc_make_Corelib_Init_Datatypes_option_Some := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__arg0, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__argv, (tptr (talignas 3%N (tptr tvoid)))) ::
               (_t'1, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_body :=
(Ssequence
  (Sset __argv
    (Efield
      (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
        (Tstruct _thread_info noattr)) _alloc
      (tptr (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 0) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Econst_long (Int64.repr 1024) tlong))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 1) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                (Tstruct _thread_info noattr)) _alloc
              (tptr (talignas 3%N (tptr tvoid)))))
          (Sassign
            (Efield
              (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                (Tstruct _thread_info noattr)) _alloc
              (tptr (talignas 3%N (tptr tvoid))))
            (Ebinop Oadd (Etempvar _t'1 (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 2) tlong)
              (tptr (talignas 3%N (tptr tvoid))))))
        (Sreturn (Some (Ecast
                         (Ebinop Oadd
                           (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                           (Econst_long (Int64.repr 1) tlong)
                           (tptr (talignas 3%N (tptr tvoid))))
                         (talignas 3%N (tptr tvoid)))))))))
|}.

Definition f_make_Corelib_Init_Datatypes_option_None := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint)
                 (talignas 3%N (tptr tvoid)))))
|}.

Definition f_make_Corelib_Init_Datatypes_nat_O := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint)
                 (talignas 3%N (tptr tvoid)))))
|}.

Definition f_make_Corelib_Init_Datatypes_nat_S := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__arg0, (talignas 3%N (tptr tvoid))) ::
                (__argv, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
        (Econst_long (Int64.repr 0) tlong)
        (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
    (Ecast (Econst_long (Int64.repr 1024) tlong) (talignas 3%N (tptr tvoid))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 1) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
    (Sreturn (Some (Ecast
                     (Ebinop Oadd
                       (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                       (Econst_long (Int64.repr 1) tlong)
                       (tptr (talignas 3%N (tptr tvoid))))
                     (talignas 3%N (tptr tvoid)))))))
|}.

Definition f_alloc_make_Corelib_Init_Datatypes_nat_S := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__arg0, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__argv, (tptr (talignas 3%N (tptr tvoid)))) ::
               (_t'1, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_body :=
(Ssequence
  (Sset __argv
    (Efield
      (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
        (Tstruct _thread_info noattr)) _alloc
      (tptr (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 0) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Econst_long (Int64.repr 1024) tlong))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 1) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                (Tstruct _thread_info noattr)) _alloc
              (tptr (talignas 3%N (tptr tvoid)))))
          (Sassign
            (Efield
              (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                (Tstruct _thread_info noattr)) _alloc
              (tptr (talignas 3%N (tptr tvoid))))
            (Ebinop Oadd (Etempvar _t'1 (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 2) tlong)
              (tptr (talignas 3%N (tptr tvoid))))))
        (Sreturn (Some (Ecast
                         (Ebinop Oadd
                           (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                           (Econst_long (Int64.repr 1) tlong)
                           (tptr (talignas 3%N (tptr tvoid))))
                         (talignas 3%N (tptr tvoid)))))))))
|}.

Definition f_make_Corelib_Init_Datatypes_unit_tt := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Sreturn (Some (Ecast (Econst_int (Int.repr 1) tint)
                 (talignas 3%N (tptr tvoid)))))
|}.

Definition f_make_VeriFFI_examples_array_prog_C_MI_pureI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__arg0, (talignas 3%N (tptr tvoid))) ::
                (__arg1, (talignas 3%N (tptr tvoid))) ::
                (__argv, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
        (Econst_long (Int64.repr 0) tlong)
        (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
    (Ecast (Econst_long (Int64.repr 2048) tlong) (talignas 3%N (tptr tvoid))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 1) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 2) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg1 (talignas 3%N (tptr tvoid))))
      (Sreturn (Some (Ecast
                       (Ebinop Oadd
                         (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                         (Econst_long (Int64.repr 1) tlong)
                         (tptr (talignas 3%N (tptr tvoid))))
                       (talignas 3%N (tptr tvoid))))))))
|}.

Definition f_alloc_make_VeriFFI_examples_array_prog_C_MI_pureI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__arg0, (talignas 3%N (tptr tvoid))) ::
                (__arg1, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__argv, (tptr (talignas 3%N (tptr tvoid)))) ::
               (_t'1, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_body :=
(Ssequence
  (Sset __argv
    (Efield
      (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
        (Tstruct _thread_info noattr)) _alloc
      (tptr (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 0) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Econst_long (Int64.repr 2048) tlong))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 1) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 2) tlong)
              (tptr (talignas 3%N (tptr tvoid))))
            (talignas 3%N (tptr tvoid)))
          (Etempvar __arg1 (talignas 3%N (tptr tvoid))))
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef
                  (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                  (Tstruct _thread_info noattr)) _alloc
                (tptr (talignas 3%N (tptr tvoid)))))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                  (Tstruct _thread_info noattr)) _alloc
                (tptr (talignas 3%N (tptr tvoid))))
              (Ebinop Oadd (Etempvar _t'1 (tptr (talignas 3%N (tptr tvoid))))
                (Econst_long (Int64.repr 3) tlong)
                (tptr (talignas 3%N (tptr tvoid))))))
          (Sreturn (Some (Ecast
                           (Ebinop Oadd
                             (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                             (Econst_long (Int64.repr 1) tlong)
                             (tptr (talignas 3%N (tptr tvoid))))
                           (talignas 3%N (tptr tvoid))))))))))
|}.

Definition f_make_VeriFFI_examples_array_prog_C_MI_bindI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__arg0, (talignas 3%N (tptr tvoid))) ::
                (__arg1, (talignas 3%N (tptr tvoid))) ::
                (__arg2, (talignas 3%N (tptr tvoid))) ::
                (__arg3, (talignas 3%N (tptr tvoid))) ::
                (__argv, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
        (Econst_long (Int64.repr 0) tlong)
        (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
    (Ecast (Econst_long (Int64.repr 4097) tlong) (talignas 3%N (tptr tvoid))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 1) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 2) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg1 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 3) tlong)
              (tptr (talignas 3%N (tptr tvoid))))
            (talignas 3%N (tptr tvoid)))
          (Etempvar __arg2 (talignas 3%N (tptr tvoid))))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                (Econst_long (Int64.repr 4) tlong)
                (tptr (talignas 3%N (tptr tvoid))))
              (talignas 3%N (tptr tvoid)))
            (Etempvar __arg3 (talignas 3%N (tptr tvoid))))
          (Sreturn (Some (Ecast
                           (Ebinop Oadd
                             (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                             (Econst_long (Int64.repr 1) tlong)
                             (tptr (talignas 3%N (tptr tvoid))))
                           (talignas 3%N (tptr tvoid))))))))))
|}.

Definition f_alloc_make_VeriFFI_examples_array_prog_C_MI_bindI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__arg0, (talignas 3%N (tptr tvoid))) ::
                (__arg1, (talignas 3%N (tptr tvoid))) ::
                (__arg2, (talignas 3%N (tptr tvoid))) ::
                (__arg3, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__argv, (tptr (talignas 3%N (tptr tvoid)))) ::
               (_t'1, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_body :=
(Ssequence
  (Sset __argv
    (Efield
      (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
        (Tstruct _thread_info noattr)) _alloc
      (tptr (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 0) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Econst_long (Int64.repr 4097) tlong))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 1) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 2) tlong)
              (tptr (talignas 3%N (tptr tvoid))))
            (talignas 3%N (tptr tvoid)))
          (Etempvar __arg1 (talignas 3%N (tptr tvoid))))
        (Ssequence
          (Sassign
            (Ederef
              (Ebinop Oadd
                (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                (Econst_long (Int64.repr 3) tlong)
                (tptr (talignas 3%N (tptr tvoid))))
              (talignas 3%N (tptr tvoid)))
            (Etempvar __arg2 (talignas 3%N (tptr tvoid))))
          (Ssequence
            (Sassign
              (Ederef
                (Ebinop Oadd
                  (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                  (Econst_long (Int64.repr 4) tlong)
                  (tptr (talignas 3%N (tptr tvoid))))
                (talignas 3%N (tptr tvoid)))
              (Etempvar __arg3 (talignas 3%N (tptr tvoid))))
            (Ssequence
              (Ssequence
                (Sset _t'1
                  (Efield
                    (Ederef
                      (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                      (Tstruct _thread_info noattr)) _alloc
                    (tptr (talignas 3%N (tptr tvoid)))))
                (Sassign
                  (Efield
                    (Ederef
                      (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                      (Tstruct _thread_info noattr)) _alloc
                    (tptr (talignas 3%N (tptr tvoid))))
                  (Ebinop Oadd
                    (Etempvar _t'1 (tptr (talignas 3%N (tptr tvoid))))
                    (Econst_long (Int64.repr 5) tlong)
                    (tptr (talignas 3%N (tptr tvoid))))))
              (Sreturn (Some (Ecast
                               (Ebinop Oadd
                                 (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                                 (Econst_long (Int64.repr 1) tlong)
                                 (tptr (talignas 3%N (tptr tvoid))))
                               (talignas 3%N (tptr tvoid))))))))))))
|}.

Definition f_make_VeriFFI_examples_array_prog_C_MI_setI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__arg0, (talignas 3%N (tptr tvoid))) ::
                (__arg1, (talignas 3%N (tptr tvoid))) ::
                (__argv, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
        (Econst_long (Int64.repr 0) tlong)
        (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
    (Ecast (Econst_long (Int64.repr 2050) tlong) (talignas 3%N (tptr tvoid))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 1) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 2) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg1 (talignas 3%N (tptr tvoid))))
      (Sreturn (Some (Ecast
                       (Ebinop Oadd
                         (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                         (Econst_long (Int64.repr 1) tlong)
                         (tptr (talignas 3%N (tptr tvoid))))
                       (talignas 3%N (tptr tvoid))))))))
|}.

Definition f_alloc_make_VeriFFI_examples_array_prog_C_MI_setI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__arg0, (talignas 3%N (tptr tvoid))) ::
                (__arg1, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__argv, (tptr (talignas 3%N (tptr tvoid)))) ::
               (_t'1, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_body :=
(Ssequence
  (Sset __argv
    (Efield
      (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
        (Tstruct _thread_info noattr)) _alloc
      (tptr (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 0) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Econst_long (Int64.repr 2050) tlong))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 1) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Sassign
          (Ederef
            (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 2) tlong)
              (tptr (talignas 3%N (tptr tvoid))))
            (talignas 3%N (tptr tvoid)))
          (Etempvar __arg1 (talignas 3%N (tptr tvoid))))
        (Ssequence
          (Ssequence
            (Sset _t'1
              (Efield
                (Ederef
                  (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                  (Tstruct _thread_info noattr)) _alloc
                (tptr (talignas 3%N (tptr tvoid)))))
            (Sassign
              (Efield
                (Ederef
                  (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                  (Tstruct _thread_info noattr)) _alloc
                (tptr (talignas 3%N (tptr tvoid))))
              (Ebinop Oadd (Etempvar _t'1 (tptr (talignas 3%N (tptr tvoid))))
                (Econst_long (Int64.repr 3) tlong)
                (tptr (talignas 3%N (tptr tvoid))))))
          (Sreturn (Some (Ecast
                           (Ebinop Oadd
                             (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                             (Econst_long (Int64.repr 1) tlong)
                             (tptr (talignas 3%N (tptr tvoid))))
                           (talignas 3%N (tptr tvoid))))))))))
|}.

Definition f_make_VeriFFI_examples_array_prog_C_MI_getI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__arg0, (talignas 3%N (tptr tvoid))) ::
                (__argv, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_vars := nil;
  fn_temps := nil;
  fn_body :=
(Ssequence
  (Sassign
    (Ederef
      (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
        (Econst_long (Int64.repr 0) tlong)
        (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
    (Ecast (Econst_long (Int64.repr 1027) tlong) (talignas 3%N (tptr tvoid))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 1) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
    (Sreturn (Some (Ecast
                     (Ebinop Oadd
                       (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                       (Econst_long (Int64.repr 1) tlong)
                       (tptr (talignas 3%N (tptr tvoid))))
                     (talignas 3%N (tptr tvoid)))))))
|}.

Definition f_alloc_make_VeriFFI_examples_array_prog_C_MI_getI := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__arg0, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__argv, (tptr (talignas 3%N (tptr tvoid)))) ::
               (_t'1, (tptr (talignas 3%N (tptr tvoid)))) :: nil);
  fn_body :=
(Ssequence
  (Sset __argv
    (Efield
      (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
        (Tstruct _thread_info noattr)) _alloc
      (tptr (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sassign
      (Ederef
        (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
          (Econst_long (Int64.repr 0) tlong)
          (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
      (Econst_long (Int64.repr 1027) tlong))
    (Ssequence
      (Sassign
        (Ederef
          (Ebinop Oadd (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
            (Econst_long (Int64.repr 1) tlong)
            (tptr (talignas 3%N (tptr tvoid)))) (talignas 3%N (tptr tvoid)))
        (Etempvar __arg0 (talignas 3%N (tptr tvoid))))
      (Ssequence
        (Ssequence
          (Sset _t'1
            (Efield
              (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                (Tstruct _thread_info noattr)) _alloc
              (tptr (talignas 3%N (tptr tvoid)))))
          (Sassign
            (Efield
              (Ederef (Etempvar __tinfo (tptr (Tstruct _thread_info noattr)))
                (Tstruct _thread_info noattr)) _alloc
              (tptr (talignas 3%N (tptr tvoid))))
            (Ebinop Oadd (Etempvar _t'1 (tptr (talignas 3%N (tptr tvoid))))
              (Econst_long (Int64.repr 2) tlong)
              (tptr (talignas 3%N (tptr tvoid))))))
        (Sreturn (Some (Ecast
                         (Ebinop Oadd
                           (Etempvar __argv (tptr (talignas 3%N (tptr tvoid))))
                           (Econst_long (Int64.repr 1) tlong)
                           (tptr (talignas 3%N (tptr tvoid))))
                         (talignas 3%N (tptr tvoid)))))))))
|}.

Definition f_get_Corelib_Init_Datatypes_option_tag := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__b, tbool) :: (__t, tulong) :: (_t'3, tulong) ::
               (_t'2, tulong) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _is_ptr (Tfunction ((talignas 3%N (tptr tvoid)) :: nil) tint
                      cc_default))
      ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
    (Sset __b (Ecast (Etempvar _t'1 tint) tbool)))
  (Sifthenelse (Etempvar __b tbool)
    (Ssequence
      (Ssequence
        (Scall (Some _t'2)
          (Evar _get_boxed_ordinal (Tfunction
                                     ((talignas 3%N (tptr tvoid)) :: nil)
                                     tulong cc_default))
          ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
        (Sset __t (Etempvar _t'2 tulong)))
      (Sswitch (Etempvar __t tulong)
        (LScons None (Sreturn (Some (Econst_int (Int.repr 0) tint))) LSnil)))
    (Ssequence
      (Ssequence
        (Scall (Some _t'3)
          (Evar _get_unboxed_ordinal (Tfunction
                                       ((talignas 3%N (tptr tvoid)) :: nil)
                                       tulong cc_default))
          ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
        (Sset __t (Etempvar _t'3 tulong)))
      (Sswitch (Etempvar __t tulong)
        (LScons None (Sreturn (Some (Econst_int (Int.repr 1) tint))) LSnil)))))
|}.

Definition f_get_Corelib_Init_Datatypes_nat_tag := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__b, tbool) :: (__t, tulong) :: (_t'3, tulong) ::
               (_t'2, tulong) :: (_t'1, tint) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _is_ptr (Tfunction ((talignas 3%N (tptr tvoid)) :: nil) tint
                      cc_default))
      ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
    (Sset __b (Ecast (Etempvar _t'1 tint) tbool)))
  (Sifthenelse (Etempvar __b tbool)
    (Ssequence
      (Ssequence
        (Scall (Some _t'2)
          (Evar _get_boxed_ordinal (Tfunction
                                     ((talignas 3%N (tptr tvoid)) :: nil)
                                     tulong cc_default))
          ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
        (Sset __t (Etempvar _t'2 tulong)))
      (Sswitch (Etempvar __t tulong)
        (LScons None (Sreturn (Some (Econst_int (Int.repr 1) tint))) LSnil)))
    (Ssequence
      (Ssequence
        (Scall (Some _t'3)
          (Evar _get_unboxed_ordinal (Tfunction
                                       ((talignas 3%N (tptr tvoid)) :: nil)
                                       tulong cc_default))
          ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
        (Sset __t (Etempvar _t'3 tulong)))
      (Sswitch (Etempvar __t tulong)
        (LScons None (Sreturn (Some (Econst_int (Int.repr 0) tint))) LSnil)))))
|}.

Definition f_get_Corelib_Init_Datatypes_unit_tag := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__t, tulong) :: (_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _get_unboxed_ordinal (Tfunction
                                   ((talignas 3%N (tptr tvoid)) :: nil)
                                   tulong cc_default))
      ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
    (Sset __t (Etempvar _t'1 tulong)))
  (Sreturn (Some (Etempvar __t tulong))))
|}.

Definition f_get_VeriFFI_examples_array_prog_C_MI_tag := {|
  fn_return := tulong;
  fn_callconv := cc_default;
  fn_params := ((__v, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__t, tulong) :: (_t'1, tulong) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Scall (Some _t'1)
      (Evar _get_boxed_ordinal (Tfunction
                                 ((talignas 3%N (tptr tvoid)) :: nil) tulong
                                 cc_default))
      ((Etempvar __v (talignas 3%N (tptr tvoid))) :: nil))
    (Sset __t (Etempvar _t'1 tulong)))
  (Sreturn (Some (Etempvar __t tulong))))
|}.

Definition f_call := {|
  fn_return := (talignas 3%N (tptr tvoid));
  fn_callconv := cc_default;
  fn_params := ((__tinfo, (tptr (Tstruct _thread_info noattr))) ::
                (__clo, (talignas 3%N (tptr tvoid))) ::
                (__arg, (talignas 3%N (tptr tvoid))) :: nil);
  fn_vars := nil;
  fn_temps := ((__f, (talignas 3%N (tptr tvoid))) ::
               (__envi, (talignas 3%N (tptr tvoid))) ::
               (__tmp, (talignas 3%N (tptr tvoid))) ::
               (_t'1, (talignas 3%N (tptr tvoid))) ::
               (_t'2,
                (tptr (Tfunction
                        ((tptr (Tstruct _thread_info noattr)) ::
                         (talignas 3%N (tptr tvoid)) ::
                         (talignas 3%N (tptr tvoid)) :: nil)
                        (talignas 3%N (tptr tvoid)) cc_default))) :: nil);
  fn_body :=
(Ssequence
  (Ssequence
    (Sset _t'2
      (Efield
        (Ederef
          (Ecast (Etempvar __clo (talignas 3%N (tptr tvoid)))
            (tptr (Tstruct _closure noattr))) (Tstruct _closure noattr))
        _func
        (tptr (Tfunction
                ((tptr (Tstruct _thread_info noattr)) ::
                 (talignas 3%N (tptr tvoid)) ::
                 (talignas 3%N (tptr tvoid)) :: nil)
                (talignas 3%N (tptr tvoid)) cc_default))))
    (Sset __f
      (Ecast
        (Etempvar _t'2 (tptr (Tfunction
                               ((tptr (Tstruct _thread_info noattr)) ::
                                (talignas 3%N (tptr tvoid)) ::
                                (talignas 3%N (tptr tvoid)) :: nil)
                               (talignas 3%N (tptr tvoid)) cc_default)))
        (talignas 3%N (tptr tvoid)))))
  (Ssequence
    (Sset __envi
      (Efield
        (Ederef
          (Ecast (Etempvar __clo (talignas 3%N (tptr tvoid)))
            (tptr (Tstruct _closure noattr))) (Tstruct _closure noattr)) _env
        (talignas 3%N (tptr tvoid))))
    (Ssequence
      (Ssequence
        (Scall (Some _t'1)
          (Ecast (Etempvar __f (talignas 3%N (tptr tvoid)))
            (tptr (Tfunction
                    ((tptr (Tstruct _thread_info noattr)) ::
                     (talignas 3%N (tptr tvoid)) ::
                     (talignas 3%N (tptr tvoid)) :: nil)
                    (talignas 3%N (tptr tvoid)) cc_default)))
          ((Etempvar __tinfo (tptr (Tstruct _thread_info noattr))) ::
           (Etempvar __envi (talignas 3%N (tptr tvoid))) ::
           (Etempvar __arg (talignas 3%N (tptr tvoid))) :: nil))
        (Sset __tmp (Etempvar _t'1 (talignas 3%N (tptr tvoid)))))
      (Sreturn (Some (Etempvar __tmp (talignas 3%N (tptr tvoid))))))))
|}.

Definition composites : list composite_definition :=
(Composite _space Struct
   (Member_plain _start (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _next (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _limit (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _rem_limit (tptr (talignas 3%N (tptr tvoid))) :: nil)
   noattr ::
 Composite _heap Struct
   (Member_plain _spaces (tarray (Tstruct _space noattr) 40) :: nil)
   noattr ::
 Composite _stack_frame Struct
   (Member_plain _next (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _root (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _prev (tptr (Tstruct _stack_frame noattr)) :: nil)
   noattr ::
 Composite _thread_info Struct
   (Member_plain _alloc (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _limit (tptr (talignas 3%N (tptr tvoid))) ::
    Member_plain _heap (tptr (Tstruct _heap noattr)) ::
    Member_plain _args (tarray (talignas 3%N (tptr tvoid)) 1024) ::
    Member_plain _fp (tptr (Tstruct _stack_frame noattr)) ::
    Member_plain _nalloc tulong :: Member_plain _odata (tptr tvoid) :: nil)
   noattr ::
 Composite _closure Struct
   (Member_plain _func
      (tptr (Tfunction
              ((tptr (Tstruct _thread_info noattr)) ::
               (talignas 3%N (tptr tvoid)) :: (talignas 3%N (tptr tvoid)) ::
               nil) (talignas 3%N (tptr tvoid)) cc_default)) ::
    Member_plain _env (talignas 3%N (tptr tvoid)) :: nil)
   noattr :: nil).

Definition global_definitions : list (ident * globdef fundef type) :=
((___compcert_va_int32,
   Gfun(External (EF_runtime "__compcert_va_int32"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((tptr tvoid) :: nil) tuint cc_default)) ::
 (___compcert_va_int64,
   Gfun(External (EF_runtime "__compcert_va_int64"
                   (mksignature (AST.Xptr :: nil) AST.Xlong cc_default))
     ((tptr tvoid) :: nil) tulong cc_default)) ::
 (___compcert_va_float64,
   Gfun(External (EF_runtime "__compcert_va_float64"
                   (mksignature (AST.Xptr :: nil) AST.Xfloat cc_default))
     ((tptr tvoid) :: nil) tdouble cc_default)) ::
 (___compcert_va_composite,
   Gfun(External (EF_runtime "__compcert_va_composite"
                   (mksignature (AST.Xptr :: AST.Xlong :: nil) AST.Xptr
                     cc_default)) ((tptr tvoid) :: tulong :: nil)
     (tptr tvoid) cc_default)) ::
 (___compcert_i64_dtos,
   Gfun(External (EF_runtime "__compcert_i64_dtos"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tlong cc_default)) ::
 (___compcert_i64_dtou,
   Gfun(External (EF_runtime "__compcert_i64_dtou"
                   (mksignature (AST.Xfloat :: nil) AST.Xlong cc_default))
     (tdouble :: nil) tulong cc_default)) ::
 (___compcert_i64_stod,
   Gfun(External (EF_runtime "__compcert_i64_stod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tlong :: nil) tdouble cc_default)) ::
 (___compcert_i64_utod,
   Gfun(External (EF_runtime "__compcert_i64_utod"
                   (mksignature (AST.Xlong :: nil) AST.Xfloat cc_default))
     (tulong :: nil) tdouble cc_default)) ::
 (___compcert_i64_stof,
   Gfun(External (EF_runtime "__compcert_i64_stof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tlong :: nil) tfloat cc_default)) ::
 (___compcert_i64_utof,
   Gfun(External (EF_runtime "__compcert_i64_utof"
                   (mksignature (AST.Xlong :: nil) AST.Xsingle cc_default))
     (tulong :: nil) tfloat cc_default)) ::
 (___compcert_i64_sdiv,
   Gfun(External (EF_runtime "__compcert_i64_sdiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_udiv,
   Gfun(External (EF_runtime "__compcert_i64_udiv"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_smod,
   Gfun(External (EF_runtime "__compcert_i64_smod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umod,
   Gfun(External (EF_runtime "__compcert_i64_umod"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___compcert_i64_shl,
   Gfun(External (EF_runtime "__compcert_i64_shl"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_shr,
   Gfun(External (EF_runtime "__compcert_i64_shr"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tulong :: tint :: nil) tulong cc_default)) ::
 (___compcert_i64_sar,
   Gfun(External (EF_runtime "__compcert_i64_sar"
                   (mksignature (AST.Xlong :: AST.Xint :: nil) AST.Xlong
                     cc_default)) (tlong :: tint :: nil) tlong cc_default)) ::
 (___compcert_i64_smulh,
   Gfun(External (EF_runtime "__compcert_i64_smulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___compcert_i64_umulh,
   Gfun(External (EF_runtime "__compcert_i64_umulh"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tulong :: tulong :: nil) tulong
     cc_default)) ::
 (___builtin_bswap64,
   Gfun(External (EF_builtin "__builtin_bswap64"
                   (mksignature (AST.Xlong :: nil) AST.Xlong cc_default))
     (tulong :: nil) tulong cc_default)) ::
 (___builtin_bswap,
   Gfun(External (EF_builtin "__builtin_bswap"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap32,
   Gfun(External (EF_builtin "__builtin_bswap32"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tuint cc_default)) ::
 (___builtin_bswap16,
   Gfun(External (EF_builtin "__builtin_bswap16"
                   (mksignature (AST.Xint16unsigned :: nil)
                     AST.Xint16unsigned cc_default)) (tushort :: nil) tushort
     cc_default)) ::
 (___builtin_clz,
   Gfun(External (EF_builtin "__builtin_clz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_clzl,
   Gfun(External (EF_builtin "__builtin_clzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_clzll,
   Gfun(External (EF_builtin "__builtin_clzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctz,
   Gfun(External (EF_builtin "__builtin_ctz"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tuint :: nil) tint cc_default)) ::
 (___builtin_ctzl,
   Gfun(External (EF_builtin "__builtin_ctzl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_ctzll,
   Gfun(External (EF_builtin "__builtin_ctzll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tulong :: nil) tint cc_default)) ::
 (___builtin_fabs,
   Gfun(External (EF_builtin "__builtin_fabs"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fabsf,
   Gfun(External (EF_builtin "__builtin_fabsf"
                   (mksignature (AST.Xsingle :: nil) AST.Xsingle cc_default))
     (tfloat :: nil) tfloat cc_default)) ::
 (___builtin_fsqrt,
   Gfun(External (EF_builtin "__builtin_fsqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_sqrt,
   Gfun(External (EF_builtin "__builtin_sqrt"
                   (mksignature (AST.Xfloat :: nil) AST.Xfloat cc_default))
     (tdouble :: nil) tdouble cc_default)) ::
 (___builtin_memcpy_aligned,
   Gfun(External (EF_builtin "__builtin_memcpy_aligned"
                   (mksignature
                     (AST.Xptr :: AST.Xptr :: AST.Xlong :: AST.Xlong :: nil)
                     AST.Xvoid cc_default))
     ((tptr tvoid) :: (tptr tvoid) :: tulong :: tulong :: nil) tvoid
     cc_default)) ::
 (___builtin_sel,
   Gfun(External (EF_builtin "__builtin_sel"
                   (mksignature (AST.Xbool :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tbool :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot,
   Gfun(External (EF_builtin "__builtin_annot"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     ((tptr tschar) :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (___builtin_annot_intval,
   Gfun(External (EF_builtin "__builtin_annot_intval"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xint
                     cc_default)) ((tptr tschar) :: tint :: nil) tint
     cc_default)) ::
 (___builtin_membar,
   Gfun(External (EF_builtin "__builtin_membar"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_va_start,
   Gfun(External (EF_builtin "__builtin_va_start"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_va_arg,
   Gfun(External (EF_builtin "__builtin_va_arg"
                   (mksignature (AST.Xptr :: AST.Xint :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: tuint :: nil) tvoid
     cc_default)) ::
 (___builtin_va_copy,
   Gfun(External (EF_builtin "__builtin_va_copy"
                   (mksignature (AST.Xptr :: AST.Xptr :: nil) AST.Xvoid
                     cc_default)) ((tptr tvoid) :: (tptr tvoid) :: nil) tvoid
     cc_default)) ::
 (___builtin_va_end,
   Gfun(External (EF_builtin "__builtin_va_end"
                   (mksignature (AST.Xptr :: nil) AST.Xvoid cc_default))
     ((tptr tvoid) :: nil) tvoid cc_default)) ::
 (___builtin_unreachable,
   Gfun(External (EF_builtin "__builtin_unreachable"
                   (mksignature nil AST.Xvoid cc_default)) nil tvoid
     cc_default)) ::
 (___builtin_expect,
   Gfun(External (EF_builtin "__builtin_expect"
                   (mksignature (AST.Xlong :: AST.Xlong :: nil) AST.Xlong
                     cc_default)) (tlong :: tlong :: nil) tlong cc_default)) ::
 (___builtin_cls,
   Gfun(External (EF_builtin "__builtin_cls"
                   (mksignature (AST.Xint :: nil) AST.Xint cc_default))
     (tint :: nil) tint cc_default)) ::
 (___builtin_clsl,
   Gfun(External (EF_builtin "__builtin_clsl"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tlong :: nil) tint cc_default)) ::
 (___builtin_clsll,
   Gfun(External (EF_builtin "__builtin_clsll"
                   (mksignature (AST.Xlong :: nil) AST.Xint cc_default))
     (tlong :: nil) tint cc_default)) ::
 (___builtin_fmadd,
   Gfun(External (EF_builtin "__builtin_fmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmsub,
   Gfun(External (EF_builtin "__builtin_fmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmadd,
   Gfun(External (EF_builtin "__builtin_fnmadd"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fnmsub,
   Gfun(External (EF_builtin "__builtin_fnmsub"
                   (mksignature
                     (AST.Xfloat :: AST.Xfloat :: AST.Xfloat :: nil)
                     AST.Xfloat cc_default))
     (tdouble :: tdouble :: tdouble :: nil) tdouble cc_default)) ::
 (___builtin_fmax,
   Gfun(External (EF_builtin "__builtin_fmax"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_fmin,
   Gfun(External (EF_builtin "__builtin_fmin"
                   (mksignature (AST.Xfloat :: AST.Xfloat :: nil) AST.Xfloat
                     cc_default)) (tdouble :: tdouble :: nil) tdouble
     cc_default)) ::
 (___builtin_debug,
   Gfun(External (EF_external "__builtin_debug"
                   (mksignature (AST.Xint :: nil) AST.Xvoid
                     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|}))
     (tint :: nil) tvoid
     {|cc_vararg:=(Some 1); cc_unproto:=false; cc_structret:=false|})) ::
 (_is_ptr,
   Gfun(External (EF_external "is_ptr"
                   (mksignature (AST.Xptr :: nil) AST.Xint cc_default))
     ((talignas 3%N (tptr tvoid)) :: nil) tint cc_default)) ::
 (_get_unboxed_ordinal, Gfun(Internal f_get_unboxed_ordinal)) ::
 (_get_boxed_ordinal, Gfun(Internal f_get_boxed_ordinal)) ::
 (_get_args, Gfun(Internal f_get_args)) ::
 (_make_Corelib_Init_Datatypes_option_Some, Gfun(Internal f_make_Corelib_Init_Datatypes_option_Some)) ::
 (_alloc_make_Corelib_Init_Datatypes_option_Some, Gfun(Internal f_alloc_make_Corelib_Init_Datatypes_option_Some)) ::
 (_make_Corelib_Init_Datatypes_option_None, Gfun(Internal f_make_Corelib_Init_Datatypes_option_None)) ::
 (_make_Corelib_Init_Datatypes_nat_O, Gfun(Internal f_make_Corelib_Init_Datatypes_nat_O)) ::
 (_make_Corelib_Init_Datatypes_nat_S, Gfun(Internal f_make_Corelib_Init_Datatypes_nat_S)) ::
 (_alloc_make_Corelib_Init_Datatypes_nat_S, Gfun(Internal f_alloc_make_Corelib_Init_Datatypes_nat_S)) ::
 (_make_Corelib_Init_Datatypes_unit_tt, Gfun(Internal f_make_Corelib_Init_Datatypes_unit_tt)) ::
 (_make_VeriFFI_examples_array_prog_C_MI_pureI, Gfun(Internal f_make_VeriFFI_examples_array_prog_C_MI_pureI)) ::
 (_alloc_make_VeriFFI_examples_array_prog_C_MI_pureI, Gfun(Internal f_alloc_make_VeriFFI_examples_array_prog_C_MI_pureI)) ::
 (_make_VeriFFI_examples_array_prog_C_MI_bindI, Gfun(Internal f_make_VeriFFI_examples_array_prog_C_MI_bindI)) ::
 (_alloc_make_VeriFFI_examples_array_prog_C_MI_bindI, Gfun(Internal f_alloc_make_VeriFFI_examples_array_prog_C_MI_bindI)) ::
 (_make_VeriFFI_examples_array_prog_C_MI_setI, Gfun(Internal f_make_VeriFFI_examples_array_prog_C_MI_setI)) ::
 (_alloc_make_VeriFFI_examples_array_prog_C_MI_setI, Gfun(Internal f_alloc_make_VeriFFI_examples_array_prog_C_MI_setI)) ::
 (_make_VeriFFI_examples_array_prog_C_MI_getI, Gfun(Internal f_make_VeriFFI_examples_array_prog_C_MI_getI)) ::
 (_alloc_make_VeriFFI_examples_array_prog_C_MI_getI, Gfun(Internal f_alloc_make_VeriFFI_examples_array_prog_C_MI_getI)) ::
 (_get_Corelib_Init_Datatypes_option_tag, Gfun(Internal f_get_Corelib_Init_Datatypes_option_tag)) ::
 (_get_Corelib_Init_Datatypes_nat_tag, Gfun(Internal f_get_Corelib_Init_Datatypes_nat_tag)) ::
 (_get_Corelib_Init_Datatypes_unit_tag, Gfun(Internal f_get_Corelib_Init_Datatypes_unit_tag)) ::
 (_get_VeriFFI_examples_array_prog_C_MI_tag, Gfun(Internal f_get_VeriFFI_examples_array_prog_C_MI_tag)) ::
 (_call, Gfun(Internal f_call)) :: nil).

Definition public_idents : list ident :=
(_call :: _get_VeriFFI_examples_array_prog_C_MI_tag ::
 _get_Corelib_Init_Datatypes_unit_tag ::
 _get_Corelib_Init_Datatypes_nat_tag ::
 _get_Corelib_Init_Datatypes_option_tag ::
 _alloc_make_VeriFFI_examples_array_prog_C_MI_getI ::
 _make_VeriFFI_examples_array_prog_C_MI_getI ::
 _alloc_make_VeriFFI_examples_array_prog_C_MI_setI ::
 _make_VeriFFI_examples_array_prog_C_MI_setI ::
 _alloc_make_VeriFFI_examples_array_prog_C_MI_bindI ::
 _make_VeriFFI_examples_array_prog_C_MI_bindI ::
 _alloc_make_VeriFFI_examples_array_prog_C_MI_pureI ::
 _make_VeriFFI_examples_array_prog_C_MI_pureI ::
 _make_Corelib_Init_Datatypes_unit_tt ::
 _alloc_make_Corelib_Init_Datatypes_nat_S ::
 _make_Corelib_Init_Datatypes_nat_S :: _make_Corelib_Init_Datatypes_nat_O ::
 _make_Corelib_Init_Datatypes_option_None ::
 _alloc_make_Corelib_Init_Datatypes_option_Some ::
 _make_Corelib_Init_Datatypes_option_Some :: _get_args ::
 _get_boxed_ordinal :: _get_unboxed_ordinal :: _is_ptr :: ___builtin_debug ::
 ___builtin_fmin :: ___builtin_fmax :: ___builtin_fnmsub ::
 ___builtin_fnmadd :: ___builtin_fmsub :: ___builtin_fmadd ::
 ___builtin_clsll :: ___builtin_clsl :: ___builtin_cls ::
 ___builtin_expect :: ___builtin_unreachable :: ___builtin_va_end ::
 ___builtin_va_copy :: ___builtin_va_arg :: ___builtin_va_start ::
 ___builtin_membar :: ___builtin_annot_intval :: ___builtin_annot ::
 ___builtin_sel :: ___builtin_memcpy_aligned :: ___builtin_sqrt ::
 ___builtin_fsqrt :: ___builtin_fabsf :: ___builtin_fabs ::
 ___builtin_ctzll :: ___builtin_ctzl :: ___builtin_ctz :: ___builtin_clzll ::
 ___builtin_clzl :: ___builtin_clz :: ___builtin_bswap16 ::
 ___builtin_bswap32 :: ___builtin_bswap :: ___builtin_bswap64 ::
 ___compcert_i64_umulh :: ___compcert_i64_smulh :: ___compcert_i64_sar ::
 ___compcert_i64_shr :: ___compcert_i64_shl :: ___compcert_i64_umod ::
 ___compcert_i64_smod :: ___compcert_i64_udiv :: ___compcert_i64_sdiv ::
 ___compcert_i64_utof :: ___compcert_i64_stof :: ___compcert_i64_utod ::
 ___compcert_i64_stod :: ___compcert_i64_dtou :: ___compcert_i64_dtos ::
 ___compcert_va_composite :: ___compcert_va_float64 ::
 ___compcert_va_int64 :: ___compcert_va_int32 :: nil).

Definition prog : Clight.program := 
  mkprogram composites global_definitions public_idents _main Logic.I.



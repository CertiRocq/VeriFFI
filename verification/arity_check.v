(** * Checking the function descriptions against the compiled program

  The specification of a foreign function, [fn_desc_to_funspec d], takes a
  [thread_info] and [fn_arity d] values, and names the function [c_name d].
  CertiRocq decides how the compiled program calls it: whether it passes the
  [thread_info] ([with tinfo] in [CertiRocq Register]) and which arguments it
  passes (none of the type arguments). Nothing relates the two, and a
  description can disagree with the program and still be proved about.

  [check_fn_desc p d] compares them, on the Clight [p] of the compiled program
  (clightgen of the [prog.c] that [CertiRocq Compile] writes): every call to
  [c_name d] in [p] must pass a [thread_info] and [fn_arity d] values, and the
  declaration of [c_name d] in [p] (from the header of the foreign functions,
  which [prog.c] includes) must take as many. *)

From Stdlib Require Import List String ZArith.
From compcert Require Import Coqlib AST Ctypes Clight Clightdefs.
From VeriFFI Require Import library.meta library.modelled.
Import ListNotations.

Section ArityCheck.

  (* The function and the parameter types of a call: the generated code casts the
     function to the type it calls it at, [((value ( * )(...)) f)(...)] *)
  Definition callee (e : expr) : option (ident * list type) :=
    match e with
    | Ecast (Evar id _) (Tpointer (Tfunction tys _ _) _)
    | Ecast (Evar id _) (Tfunction tys _ _)
    | Evar id (Tfunction tys _ _) => Some (id, tys)
    | _ => None
    end.

  Fixpoint calls_stmt (s : statement) : list (ident * list type) :=
    match s with
    | Scall _ e _ => match callee e with Some c => [c] | None => [] end
    | Ssequence s1 s2 | Sifthenelse _ s1 s2 | Sloop s1 s2 =>
      calls_stmt s1 ++ calls_stmt s2
    | Sswitch _ ls => calls_lstmt ls
    | Slabel _ s => calls_stmt s
    | _ => []
    end
  with calls_lstmt (ls : labeled_statements) : list (ident * list type) :=
    match ls with
    | LSnil => []
    | LScons _ s ls => calls_stmt s ++ calls_lstmt ls
    end.

  (* The calls of the functions of [p] *)
  Definition prog_calls (p : Clight.program) : list (ident * list type) :=
    flat_map (fun '(_, g) =>
                match g with
                | Gfun (Internal f) => calls_stmt (fn_body f)
                | _ => []
                end) (prog_defs p).

  (* The parameter types of the external function [id] that [p] declares *)
  Definition prog_decl (p : Clight.program) (id : ident) : option (list type) :=
    match find (fun '(id', _) => Pos.eqb id id') (prog_defs p) with
    | Some (_, Gfun (External _ tys _ _)) => Some tys
    | _ => None
    end.

  Definition is_thread_info (t : type) : bool :=
    match t with
    | Tpointer (Tstruct id _) _ => Pos.eqb id (ident_of_string "thread_info")
    | _ => false
    end.

  (* Whether parameters of types [tys] are a [thread_info] and [n] values *)
  Definition tinfo_and_values (n : nat) (tys : list type) : bool :=
    match tys with
    | t :: tys' => is_thread_info t && Nat.eqb (length tys') n
    | [] => false
    end.

  Variant arity_result :=
  | arity_ok
  | not_called
    (* the program does not call [c_name d]: a wrong name, or a function that this
       program does not use *)
  | call_mismatch (tys : list type)
    (* a call to [c_name d] does not pass a [thread_info] and [fn_arity d] values:
       [tys] are its parameter types *)
  | decl_mismatch (tys : list type)
    (* [c_name d] is declared with the parameter types [tys], not a [thread_info]
       and [fn_arity d] values *)
  .

  Definition check_fn_desc (p : Clight.program) (d : fn_desc) : arity_result :=
    let id := ident_of_string (c_name d) in
    let ok := tinfo_and_values (fn_arity d) in
    match filter (fun c => Pos.eqb (fst c) id) (prog_calls p) with
    | [] => not_called
    | calls =>
      match find (fun c => negb (ok (snd c))) calls with
      | Some (_, tys) => call_mismatch tys
      | None =>
        match prog_decl p id with
        | Some tys => if ok tys then arity_ok else decl_mismatch tys
        | None => arity_ok
        end
      end
    end.

  (* The descriptions in [ds] that disagree with [p], with what is wrong *)
  Definition arity_errors (p : Clight.program) (ds : list fn_desc)
    : list (string * arity_result) :=
    flat_map (fun d =>
                match check_fn_desc p d with
                | arity_ok => []
                | r => [(c_name d, r)]
                end) ds.

End ArityCheck.

(* [check_arities p ds] proves that the descriptions [ds] agree with the program [p];
   if they do not, it fails, showing the ones that do not, and why. *)
Ltac check_arities :=
  match goal with
  | |- arity_errors ?p ?ds = [] =>
    let e := eval vm_compute in (arity_errors p ds) in
    match e with
    | [] => vm_compute; reflexivity
    | _ => fail 1 "The function descriptions disagree with the compiled program:" e
    end
  end.

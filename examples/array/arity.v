(* The descriptions of the foreign functions of this example agree with how
   CertiRocq's compiled program calls them: see verification/arity_check.v *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import String.
Open Scope string_scope.
Require Import VeriFFI.verification.arity_check.
Require VeriFFI.examples.array.prog_clight.
Require Import VeriFFI.examples.array.model.

Lemma arities :
  arity_errors VeriFFI.examples.array.prog_clight.prog
    [ Array_Proofs.runM_desc ] = [].
Proof. check_arities. Qed.

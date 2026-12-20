(* The descriptions of the foreign functions of this example agree with how
   CertiRocq's compiled program calls them: see verification/arity_check.v *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import String.
Open Scope string_scope.
Require Import VeriFFI.verification.arity_check.
Require VeriFFI.examples.uint63nat.prog_clight.
Require Import VeriFFI.examples.uint63nat.model.

Lemma arities :
  arity_errors VeriFFI.examples.uint63nat.prog_clight.prog
    [ UInt63_Proofs.from_nat_desc; UInt63_Proofs.to_nat_desc; UInt63_Proofs.add_desc ] = [].
Proof. check_arities. Qed.

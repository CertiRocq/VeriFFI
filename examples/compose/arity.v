(* The descriptions of the foreign functions of this example agree with how
   CertiRocq's compiled program calls them: see verification/arity_check.v *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import String.
Open Scope string_scope.
Require Import VeriFFI.verification.arity_check.
Require VeriFFI.examples.compose.prog_clight.
Require Import VeriFFI.examples.compose.model.

Lemma arities :
  arity_errors VeriFFI.examples.compose.prog_clight.prog
    [ Compose_Proofs.compose_ep ] = [].
Proof. check_arities. Qed.

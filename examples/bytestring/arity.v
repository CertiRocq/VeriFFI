(* The descriptions of the foreign functions of this example agree with how
   CertiRocq's compiled program calls them: see verification/arity_check.v *)
From Stdlib Require Import List.
Import ListNotations.
From Stdlib Require Import String.
Open Scope string_scope.
Require Import VeriFFI.verification.arity_check.
Require VeriFFI.examples.bytestring.prog_clight.
Require Import VeriFFI.examples.bytestring.model.

Lemma arities :
  arity_errors VeriFFI.examples.bytestring.prog_clight.prog
    (* not unpack_desc: this program does not call unpack *)
    [ Bytestring_Proofs.append_desc; Bytestring_Proofs.pack_desc; Bytestring_Proofs.runM_desc ] = [].
Proof. check_arities. Qed.

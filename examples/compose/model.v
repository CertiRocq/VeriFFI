Require Import ZArith.
Require Import Psatz.
Require Import String.
Open Scope string.

Require Import VeriFFI.library.isomorphism.
Require Import VeriFFI.library.meta.
Require Import VeriFFI.library.modelled.

Require Import VeriFFI.examples.compose.prog.

Module FM <: Compose.
  Definition compose {A B C} (g : B -> C) (f : A -> B) : A -> C :=
    fun x => g (f x).
End FM.

Module Compose_Proofs.
  Definition compose_ep : fn_desc :=
    {| fn_type_reified :=
       @TYPEPARAM _ (fun A R_A =>
         @TYPEPARAM _ (fun B R_B =>
           @TYPEPARAM _ (fun C R_C =>
             @ARG _ (B -> C) (@transparent _ (@InGraph_fun _ _ (@foreign_in_graph B R_B) (@foreign_in_graph C R_C))) (fun g =>
               @ARG _ (A -> B) (@transparent _ (@InGraph_fun _ _ (@foreign_in_graph A R_A) (@foreign_in_graph B R_B))) (fun f =>
                 (* CertiRocq passes the argument of the resulting function too *)
                 @ARG _ A (@transparent _ (@foreign_in_graph A R_A)) (fun x =>
                   @RES _ C (@transparent _ (@foreign_in_graph C R_C))))))))
     ; foreign_fn := @C.compose
     ; model_fn := fun '(A; (_; (B; (_; (C; (_; (g; (f; (x; tt))))))))) => @FM.compose A B C g f x
     ; fn_arity := 3
     ; c_name := "compose"
     |}.

  Axiom compose_properties : model_spec compose_ep.

(* commented out to reduce chatter in build
  Eval cbn in model_spec compose_ep.
*)
  Lemma compose_pf :
    forall {A B C} (g : B -> C) (f : A -> B) (x : A),
      C.compose g f x = FM.compose g f x.
  Proof.
    intros A B C g f x.
    props compose_properties.
    auto.
  Qed.

End Compose_Proofs.

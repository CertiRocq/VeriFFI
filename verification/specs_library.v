(** * Library for Specifications

Kathrin Stark, 2021.
 *)

From VeriFFI.library Require Export base_representation.
From VeriFFI.verification Require Export graph_add.
From CertiGraph.CertiGC Require Import GCGraph gc_stack env_graph_gc spatial_gcgraph.
Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
(* TODO: Dependency. *)

(** ** Library definitions for specifications *)

Require Import VST.floyd.proofauto.
From compcert Require Import export.Clightdefs.
(* Defining a canonical ident for [thread_info] so that
   we do not have to import a file compiled by Clightgen. *)
Definition _thread_info : ident := ident_of_string "thread_info".

(** Custom types for thread info *)
Definition thread_info_type := Tstruct _thread_info noattr.
Definition thread_info := tptr thread_info_type.

(* Representation of rep_type as a C value *)
Definition rep_type_val (g : graph) (x : rep_type) : val :=
match x with
| repZ y => odd_Z2val y
| repOut p => GC_Pointer2val p
| repNode v => vertex_address g v
end.

(** *** Graph Conditions *)

Definition array_type := int_or_ptr_type.

(** Propositional conditions from the garbage collector specification and getting the isomorphism property for the garbage collector:
The thread_info has to be a new one, roots and outlier stay preserved *)
Definition gc_condition_prop g (t_info: GCGraph.thread_info) roots outlier   (rmst : remset) :=
  garbage_collect_condition g (pt_heap (ti_heap t_info))
  /\ super_compatible g (pt_heap (ti_heap t_info))
       (frames2rootpairs (ti_frames t_info)) roots outlier
  /\ safe_to_copy_heap g (pt_heap (ti_heap t_info))
  /\ gc_correct.sound_gc_graph g
  /\ copy_compatible g.
(* Note: the remembered-set invariant is *not* part of [gc_condition_prop].
   It is stated (as in CertiGC's [garbage_collect_spec]) for the separately
   tracked remset heap [rh], see [full_gc] below.  Stating it here for
   [rs_heap (ti_heap t_info)] is not preserved by the GC spec, which only
   talks about [rh]. [rmst] is kept as a parameter for now. *)
(*
Definition space_rest_rep {cs : compspecs} (sp: space): mpred :=
  if (Val.eq sp.(space_start) nullval)
  then emp
  else data_at_ (space_sh sp)
                (tarray int_or_ptr_type (sp.(total_space) - sp.(used_space)))
                (offset_val (WORD_SIZE * used_space sp) sp.(space_start)).

Definition heap_rest_rep {cs: compspecs} (hp: heap): mpred :=
  iter_sepcon space_rest_rep hp.(spaces).
*)

(* CertiGraph splits the [thread_info] struct of [before_gc_thread_info_rep] into
   its fields and its [args], owned separately by the collector's specifications.
   The proofs here use it as one struct, as CertiGraph did before. *)
Lemma before_gc_thread_info_rep_eq sh (t_info : GCGraph.thread_info) ti :
  spatial_gcgraph.before_gc_thread_info_rep sh t_info ti =
  (data_at sh env_graph_gc.thread_info_type
     (offset_val (WORD_SIZE * used_space (heap_head (pt_heap (ti_heap t_info))))
        (space_start (heap_head (pt_heap (ti_heap t_info)))),
       (offset_val (WORD_SIZE * available_space (heap_head (pt_heap (ti_heap t_info))))
          (space_start (heap_head (pt_heap (ti_heap t_info)))),
         (t_info.(ti_heap_p), (t_info.(ti_args), (ti_fp t_info,
           (Vptrofs (t_info.(ti_nalloc)), nullval)))))) ti *
   frames_rep sh (ti_frames t_info) *
   heap_management_rep sh t_info)%logic.
Proof.
  unfold spatial_gcgraph.before_gc_thread_info_rep,
         spatial_gcgraph.before_gc_thread_info_shell_rep.
  cbv zeta.
  rewrite <- spatial_gcgraph.thread_info_fields_args_eq.
  apply pred_ext; cancel.
Qed.

(* The [thread_info] struct as the fields that [garbage_collect] takes and the
   [args], which its callers keep *)
Lemma thread_info_split sh alloc limit hp args fp nalloc t :
  @data_at env_graph_gc.CompSpecs sh env_graph_gc.thread_info_type
    (alloc, (limit, (hp, (args, (fp, (nalloc, nullval)))))) t
  = (spatial_gcgraph.thread_info_fields_rep sh alloc limit hp fp nalloc t *
     @field_at env_graph_gc.CompSpecs sh env_graph_gc.thread_info_type
       [StructField gc_stack._args] args t)%logic.
Proof.
  unfold spatial_gcgraph.thread_info_fields_rep.
  apply pred_ext; unfold_data_at (data_at _ _ _ t); cancel.
Qed.

(* Unfolds [before_gc_thread_info_rep] to its form above *)
Ltac unfold_before_gc_thread_info_rep :=
  rewrite ?before_gc_thread_info_rep_eq.

(* Full condition for the garbage collector *)
Definition full_gc g
    (t_info : GCGraph.thread_info) roots outlier ti rh rmst sh gv :=
  (  (outlier_rep outlier *
      before_gc_thread_info_rep sh t_info ti *
      heap_remset_rep g
        (pt_heap (ti_heap t_info)) rh *
      remset_rep sh g rmst *
      graph_rep g *
      spatial_gcgraph.all_string_constants Ers gv)
     && !! (gc_condition_prop g t_info roots outlier rmst /\
            remembered_set_ok 0 g
              (pt_heap (ti_heap t_info))
              outlier rh rmst))%logic.

Lemma full_gc_fold :
  forall gv g t_info roots outlier ti sh rh rmst,
    gc_condition_prop g t_info roots outlier rmst ->
    remembered_set_ok 0 g
      (pt_heap (ti_heap t_info)) outlier rh rmst ->

    outlier_rep outlier *
    before_gc_thread_info_rep sh t_info ti *
    heap_remset_rep g (pt_heap (ti_heap t_info)) rh *
    remset_rep sh g rmst *
    graph_rep g *
    spatial_gcgraph.all_string_constants Ers gv
    |-- full_gc g t_info roots outlier ti rh rmst sh gv.
Proof.
  intros.
  unfold full_gc.
  entailer!.
Qed.

Definition frame_rep sh (fr vr prev: val) (al: list val) :=
  (*  fr is the address of the frame struct; vr is the local array address;
      prev is the previous top-of-stack; al is the list of valid values
  *)
  (data_at sh (Tstruct _stack_frame noattr)
    (offset_val (sizeof(int_or_ptr_type)*Zlength al) vr, (vr, prev)) fr
   * data_at sh (tarray int_or_ptr_type (Zlength al)) al vr)%logic.

Definition frame_rep_ sh (fr vr prev: val) (n: Z) :=
  (*  fr is the address of the frame struct; vr is the local array address;
      prev is the previous top-of-stack; n is the size of the local array;
      there are no valid values at present
  *)
  (data_at sh (Tstruct _stack_frame noattr)
    (Vundef, (vr, prev)) fr
   * data_at_ sh (tarray int_or_ptr_type n) vr)%logic.

Lemma frame_rep__fold: forall sh (fr vr prev: val) (n: Z) (any: val),
    data_at sh (Tstruct _stack_frame noattr) (any, (vr, prev)) fr
   * data_at_ sh (tarray int_or_ptr_type n) vr
  |-- frame_rep_ sh fr vr prev n.
Proof. intros. unfold frame_rep_. cancel.
  do 2 unfold_data_at (data_at _ _ _ _). cancel.
Qed.

Definition frame_rep_surplus sh (fr vr: val) (n: Z) (al: list val) :=
  ( !! @field_compatible env_graph_gc.CompSpecs (tarray int_or_ptr_type n) [] vr 
   && (@data_at_ env_graph_gc.CompSpecs (Share.comp sh) (Tstruct gc_stack._stack_frame noattr) fr *
       @data_at_ env_graph_gc.CompSpecs (Share.comp sh) (tarray int_or_ptr_type n) vr *
       @data_at_ env_graph_gc.CompSpecs sh (tarray int_or_ptr_type (n-Zlength al))
       (@field_address0 env_graph_gc.CompSpecs (tarray int_or_ptr_type n) [ArraySubsc (Zlength al)] vr)))%logic.

Lemma frame_rep_fold: forall sh (fr vr prev: val) (n: Z) (al: list val),
  Zlength al <= n ->
  (@data_at env_graph_gc.CompSpecs Tsh (Tstruct gc_stack._stack_frame noattr)
    (offset_val (sizeof(int_or_ptr_type)*Zlength al) vr, (vr, prev)) fr
   * @data_at env_graph_gc.CompSpecs Tsh (tarray int_or_ptr_type n) (al++Zrepeat Vundef (n-Zlength al)) vr)%logic
  |-- frame_rep sh fr vr prev al
      * frame_rep_surplus sh fr vr n al.
Proof.
intros. unfold frame_rep, frame_rep_surplus.
 entailer!.
 rewrite <- (data_at_share_join sh _ Tsh (tarray int_or_ptr_type _) _ vr (join_comp_Tsh sh)).
 rewrite (split2_data_at_Tarray_app (Zlength al) _ sh); auto.
 2: list_solve.
 rewrite <- (data_at_share_join sh _ Tsh (Tstruct gc_stack._stack_frame noattr) _ fr (join_comp_Tsh sh)).
 cancel.
Qed.

Lemma frame_rep_unfold: forall sh fr vr prev n (al: list val), 
 writable_share sh ->
 Zlength al <= n ->
  @data_at env_graph_gc.CompSpecs sh (Tstruct gc_stack._stack_frame noattr) (offset_val (sizeof(int_or_ptr_type)*Zlength al) vr, (vr, prev)) fr
  * @data_at env_graph_gc.CompSpecs sh (tarray int_or_ptr_type (Zlength al)) al vr
  * frame_rep_surplus sh fr vr n al
|-- @data_at env_graph_gc.CompSpecs Tsh (Tstruct gc_stack._stack_frame noattr) (Vundef, (vr, prev)) fr
      * @data_at_ env_graph_gc.CompSpecs Tsh (tarray int_or_ptr_type n) vr.
Proof.
intros.
unfold frame_rep_surplus.
Intros.
saturate_local.
simplify_value_fits in H3.
destruct H3 as [? [? ?] ].
rewrite <- (data_at__share_join sh _ Tsh (tarray int_or_ptr_type _) vr (join_comp_Tsh sh)).
rewrite <- (data_at_share_join sh _ Tsh (Tstruct gc_stack._stack_frame noattr) _ fr (join_comp_Tsh sh)).
do 2 unfold_data_at (data_at sh (Tstruct gc_stack._stack_frame noattr) _ _).
rewrite (split2_data_at__Tarray_app (Zlength al) n sh) by (auto; list_solve).
cancel.
apply derives_refl'; apply nonreadable_data_at_eq.
eapply writable_not_join_readable; try eassumption.
eexists; apply join_comp_Tsh.
simpl.
split; intro FIT; simplify_value_fits in FIT; destruct FIT as [? [? ?] ];
simplify_value_fits; split3; auto.
Qed.

Definition exterior_t_of_rep_type (v : rep_type) : exterior_t :=
  match v with
  | repZ i => ExteriorUnboxed i
  | repOut p => ExteriorOutlier p
  | repNode x => ExteriorVertex x
  end.

Definition rep_type_of_exterior_t (v : exterior_t) : rep_type :=
  match v with
  | ExteriorUnboxed i => repZ i
  | ExteriorOutlier p => repOut p
  | ExteriorVertex x => repNode x
  end.


Lemma exterior_t_of_rep_type_of_exterior_t: forall r, exterior_t_of_rep_type (rep_type_of_exterior_t r) = r.
Proof.
destruct r; try destruct s; simpl; auto.
Qed.

Lemma rep_type_of_exterior_t_of_rep_type: forall r, rep_type_of_exterior_t (exterior_t_of_rep_type r) = r.
Proof.
destruct r; auto.
Qed.

Lemma graph_iso_Zlength: 
  forall (g1 :graph) (roots1: list exterior_t)
         (g2: graph) (roots2: list exterior_t),
    gc_graph_iso g1 roots1 g2 roots2 ->
    Zlength roots1 = Zlength roots2.
Proof.
intros.
destruct H as [? [? [? [? [? _ ] ] ] ] ].
subst.
list_solve.
Qed.

(* BEGIN patch for any VST versions 2.12,2.13  (perhaps won't be needed in 2.14) *)

Lemma typed_false_tlong_Vlong:
  forall v, typed_false tlong (Vlong v) -> v = Int64.zero.
Proof.
intros.
unfold typed_false, strict_bool_val in H. simpl in H.
pose proof (Int64.eq_spec v Int64.zero).
destruct (Int64.eq v Int64.zero); auto. discriminate.
Qed.

Lemma repr_inj_signed64:
  forall i j,
    Int64.min_signed <= i <= Int.max_signed ->
    Int64.min_signed <= j <= Int.max_signed ->
    Int64.repr i = Int64.repr j -> i=j.
Proof.
intros.
rewrite <- (Int64.signed_repr i) by rep_lia.
rewrite <- (Int64.signed_repr j) by rep_lia.
congruence.
Qed.

Ltac do_repr_inj H ::=
   simpl typeof in H;  (* this 'simpl' should be fine, since its argument is just clightgen-produced ASTs *)
   cbv delta [Int64.zero Int.zero] in H;
   lazymatch type of H with
      | typed_true _ ?A => 
           change (typed_true tuint) with (typed_true tint) in H;
           change (typed_true tulong) with (typed_true tlong) in H;
          let B := eval hnf in A in change A with B in H;
          try first
               [ simple apply typed_true_of_bool' in H
               | simple apply typed_true_ptr in H
               | simple apply typed_true_ptr' in H
               | apply typed_true_negb_bool_val_p in H
               | simple apply typed_true_tint_Vint in H
               | apply typed_true_nullptr3 in H
               | simple apply typed_true_Ceq_eq' in H
               | apply typed_true_nullptr4 in H
               | simple apply typed_true_Cne_neq' in H
               | simple apply typed_true_tlong_Vlong in H
              ]
      | typed_false _ ?A => 
           change (typed_false tuint) with (typed_false tint) in H;
           change (typed_false tulong) with (typed_false tlong) in H;
           let B := eval hnf in A in change A with B in H;
           try first
               [ simple apply typed_false_of_bool' in H
               | simple apply typed_false_ptr_e in H
               | simple apply typed_false_negb_bool_val_p in H; [| solve [auto ] ]
               | apply typed_false_negb_bool_val_p' in H
               | simple apply typed_false_tint_Vint in H
               | apply typed_false_nullptr3 in H
               | simple apply typed_false_Ceq_neq' in H
               | apply typed_false_nullptr4 in H
               | simple apply typed_false_Cne_eq' in H
               | simple apply typed_false_tlong_Vlong in H
               ]
     | _ => idtac
    end;
   rewrite ?ptrofs_to_int_repr in H;
   rewrite ?ptrofs_to_int64_repr in H by reflexivity;
   repeat (rewrite -> negb_true_iff in H || rewrite -> negb_false_iff in H);
   try apply int_eq_e in H;
   try apply int64_eq_e in H;
   try apply ptrofs_eq_e in H;
   match type of H with
(*  don't do these, because they weaken the statement, unfortunately.
          | _ <> _ => apply repr_neq_e (*int_eq_false_e*) in H
          | _ <> _ => apply repr64_neq_e in H
*)
          | _ <> _ => let H' := fresh H "'" in assert (H' := repr_neq_e _ _ H)
          | _ <> _ => let H' := fresh H "'" in assert (H' := repr64_neq_e _ _ H)
          | Int.eq _ _ = false => apply int_eq_false_e in H
          | Int64.eq _ _ = false => apply int64_eq_false_e in H
          | Ptrofs.eq _ _ = false => apply ptrofs_eq_false_e in H
          | _ => idtac
  end;
  first [ simple apply repr_inj_signed in H; [ | rep_lia | rep_lia ]
         | simple apply repr_inj_unsigned in H; [ | rep_lia | rep_lia ]
         | simple apply repr_inj_signed64 in H; [ | rep_lia | rep_lia ]
         | simple apply repr_inj_unsigned64 in H; [ | rep_lia | rep_lia ]
         | simple apply repr_inj_signed' in H; [ | rep_lia | rep_lia ]
         | simple apply repr_inj_unsigned' in H; [ | rep_lia | rep_lia ]
         | simple apply ltu_repr in H; [ | rep_lia | rep_lia]
         | simple apply ltu_repr64 in H; [ | rep_lia | rep_lia]
         | simple apply ltu_repr_false in H; [ | rep_lia | rep_lia]
         | simple apply ltu_repr_false64 in H; [ | rep_lia | rep_lia]
         | simple apply ltu_inv in H; cleanup_repr H
         | simple apply ltu_inv64 in H; cleanup_repr H
         | simple apply ltu_false_inv in H; cleanup_repr H
         | simple apply ltu_false_inv64 in H; cleanup_repr H
         | simple apply lt_repr in H; [ | rep_lia | rep_lia]
         | simple apply lt_repr64 in H; [ | rep_lia | rep_lia]
         | simple apply lt_repr_false in H; [ | rep_lia | rep_lia]
         | simple apply lt_repr_false64 in H; [ | rep_lia | rep_lia]
         | simple apply lt_inv in H; cleanup_repr H
         | simple apply lt_inv64 in H; cleanup_repr H
         | simple apply lt_false_inv in H; cleanup_repr H
         | simple apply lt_false_inv64 in H; cleanup_repr H
         | idtac
         ];
    rewrite ?Byte_signed_lem, ?Byte_signed_lem',
                 ?int_repr_byte_signed_eq0, ?int_repr_byte_signed_eq0
      in H.

(* BEGIN delete this in the next VST release that has Ltac prove_cs_preserve_type
Converging two compspecs fit together.
*)
Ltac prove_cs_preserve_type := 
reflexivity || 
lazymatch goal with |- cs_preserve_type ?a ?b ?CCE ?t = true =>
 tryif is_evar CCE 
 then fail 2 "Before using change_compspecs, define an Instance of change_composite_env"
 else tryif unify (cs_preserve_type a b CCE t) false
 then let id := constr:(match t with Tstruct i _ => Some i | Tunion i _ => Some i | _ => None end) in 
      let id := eval hnf in id in 
      lazymatch id with 
      | None => fail 2 "change_compspecs fails because the two compspecs environments disagree on the definition of type" t "(that is," 
a "versus" b ")"
      | Some ?id' => let ca := constr:(@get_co a id') in
               let cb := constr:(@get_co b id') in
               let ca := eval hnf in ca in
               let cb := eval hnf in cb in
               fail 2 "change_compspecs fails because the two compspecs environments disagree on the definition of type" t
                 ". That is," a "claims" ca "while" b "claims" cb
       end
 else fail
end.

Ltac change_compspecs' cs cs' ::=
  lazymatch goal with
  | |- context [@data_at cs' ?sh ?t ?v1] => erewrite (@data_at_change_composite cs' cs _ sh t); [| apply JMeq_refl | prove_cs_preserve_type]
  | |- context [@field_at cs' ?sh ?t ?gfs ?v1] => erewrite (@field_at_change_composite cs' cs _ sh t gfs); [| apply JMeq_refl | prove_cs_preserve_type]
  | |- context [@data_at_ cs' ?sh ?t] => erewrite (@data_at__change_composite cs' cs _ sh t); [| prove_cs_preserve_type]
  | |- context [@field_at_ cs' ?sh ?t ?gfs] => erewrite (@field_at__change_composite cs' cs _ sh t gfs); [| prove_cs_preserve_type]
  | |- _ => 
    match goal with 
  | |- context [?A cs'] => 
     idtac "Warning: attempting change_compspecs on user-defined mpred:" A;
         change (A cs') with (A cs)
  | |- context [?A cs' ?B] => 
     idtac "Warning: attempting change_compspecs on user-defined mpred:" A;
         change (A cs' B) with (A cs B)
  | |- context [?A cs' ?B ?C] => 
     idtac "Warning: attempting change_compspecs on user-defined mpred:" A;
         change (A cs' B C) with (A cs B C)
  | |- context [?A cs' ?B ?C ?D] => 
     idtac "Warning: attempting change_compspecs on user-defined mpred:" A;
         change (A cs' B C D) with (A cs B C D)
  | |- context [?A cs' ?B ?C ?D ?E] => 
     idtac "Warning: attempting change_compspecs on user-defined mpred:" A;
         change (A cs' B C D E) with (A cs B C D E)
  | |- context [?A cs' ?B ?C ?D ?E ?F] => 
     idtac "Warning: attempting change_compspecs on user-defined mpred:" A;
         change (A cs' B C D E F) with (A cs B C D E F)
   end
 end.
(* END delete this in the next VST release that has Ltac prove_cs_preserve_type *)


Ltac limited_change_compspecs' cs cs' :=
  lazymatch goal with
  | |- context [@data_at cs' ?sh ?t ?v1] => erewrite (@data_at_change_composite cs' cs _ sh t); [| apply JMeq_refl | prove_cs_preserve_type]
  | |- context [@field_at cs' ?sh ?t ?gfs ?v1] => erewrite (@field_at_change_composite cs' cs _ sh t gfs); [| apply JMeq_refl | prove_cs_preserve_type]
  | |- context [@data_at_ cs' ?sh ?t] => erewrite (@data_at__change_composite cs' cs _ sh t); [| prove_cs_preserve_type]
  | |- context [@field_at_ cs' ?sh ?t ?gfs] => erewrite (@field_at__change_composite cs' cs _ sh t gfs); [| prove_cs_preserve_type]
  end.

Ltac limited_change_compspecs cs :=
 match goal with |- context [?cs'] =>
   match type of cs' with compspecs =>
     try (constr_eq cs cs'; fail 1);
     limited_change_compspecs' cs cs';
     repeat limited_change_compspecs' cs cs'
   end
end.


#[export] Instance Inhabitant_rep_type: Inhabitant rep_type.
constructor. apply 0.
Defined.

(* Trying to rewrite with something like: *)
(* Lemma aux : forall P ps, (A' xs' ps' -> P ps') -> (A xs ps -> P ps) *)
Lemma combined_sigT_in_arg :
  forall (A : Type) (P : A -> Type) (T : forall (p : {x : A & P x}), Type),
     (forall (a1 : A) (a2: P a1), T (existT _ a1 a2)) -> (forall (p : {x : A & P x}), T p).
Proof. intros A P T f p. destruct p. apply f. Qed.

Lemma separate_sigT_in_arg :
  forall (A : Type) (P : A -> Type) (T : forall (p : {x : A & P x}), Type),
      (forall (p : {x : A & P x}), T p) -> (forall (a1 : A) (a2: P a1), T (existT _ a1 a2)).
Proof. auto. Qed.


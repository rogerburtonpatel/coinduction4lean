
(** * tests for the exported tactics *)

Require Import all.
Import CoindNotations.
    
Section s.

  (** on binary relations on natural numbers *)
  Variables b c s: mon (nat -> nat -> Prop).
  Infix "~" := (gfp b) (at level 80).
  Notation "x ≡[ R ] y" := (` R x y) (at level 80).
  Notation "x ≡ y" := (` _ x y) (at level 80).
  Notation "x [≡] y" := (b ` _ x y) (at level 80).
  Goal 5 ~ 6.
  Proof.
    coinduction R H.
    Restart.
  Proof.
    coinduction R _.
  Abort.
  Goal (5 ~ 6) /\ (7 ~ 8).
  Proof.
    coinduction R H.
    Restart.
  Proof.
    coinduction R [H H'].
  Abort.
  Goal forall n, n+n ~ n+n.
  Proof.
    coinduction R H.
  Abort.
  Goal forall n m (k: n=m), n+n ~ m+m.
  Proof.
    coinduction R H.
  Abort.
  Goal forall n m (k: n=m), (n+n ~ m+m) /\ forall k, n+k ~ k+m.
  Proof.
    coinduction R H.
  Abort.
  Goal gfp b 5 6 /\ gfp c 7 8.
  Proof.
    Fail coinduction R H.       (* duly failing: several gfps *)
  Abort.
  
  Goal 5 ~ 6.
  Proof.
    coinduction R H.
    cut (4 ≡[R] 5). admit.
    accumulate H'.
    cut (3 ≡[R] 2). admit.
    accumulate H''. 
    cut ((forall x, x ≡[R] 1) /\ 0 ≡[R] 18). admit.
    accumulate [H''' H'''']. 
  Abort.

  
  Abbreviation b' := (cap s (converse ° s ° converse)).
  Goal forall n m, gfp b' n m.
  Proof.
    coinduction R H.
    symmetric.
  Abort.  
  Goal forall n m, gfp b' (n+m) (m+n).
  Proof.
    coinduction R H.
    symmetric. 
  Abort.  
  Goal forall n m, gfp b' (n+m) (m+m).
  Proof.
    Fail symmetric.
    coinduction R H.
    Fail symmetric.             (* TOFIX: message (problem is that "tac1;[tac2|]" 
                                   fails to report the error messages from tac2) *)
    symmetric using idtac.
    Fail default_sym_tac.
  Abort.  
  Goal forall n m, (forall a, gfp b' (n+a) (a+m)) /\ (forall b, gfp b' (b+m) (n+b)).
  Proof.
    coinduction R H.
    symmetric. 
  Abort.
  
End s.

(** [symmetric] states the symmetry requirement in a user-friendly way:
    with the user's bound names, and a plain relation type *)
Section sym_names.
  Variable s : mon (nat -> nat -> Prop).
  Abbreviation b' := (cap s (converse ° s ° converse)).
  Goal forall n m, gfp b' (n+m) (m+n).
  Proof.
    coinduction R H.
    symmetric using (intro R'; lazymatch type of R' with nat -> nat -> Prop => idtac end;
                     intros; apply (H0 m n)).
  Abort.
End sym_names.

(** support for heterogeneous relations of arbitrary arity *)
Section h.
  Variable b: mon (nat -> bool -> nat+bool -> unit -> Prop).

  Goal gfp b 4 true (inl 5) tt.
  Proof.
    coinduction R H.
    cut (forall c, `R 3 c (inr c) tt). admit.
    accumulate H'.
    cut (forall n, `R n false (inl n) tt). admit.
    accumulate H''.
  Abort.
End h.

(** even dependent arities *)
Section h.
  Variable T: nat -> Type.
  Variable f: forall n, T n.
  Variable b: mon (forall n, T n -> T (n+n) -> Prop).

  Goal gfp b _ (f 2) (f 4).
  Proof.
    coinduction R H.
    cut (forall n x, `R _ (f n) x). admit.
    accumulate H'. 
  Abort.
End h.

(** step/unstep  *)
Section u.

Variable X : Type.
Variable b : mon (X -> Prop).

Goal forall x, gfp b x -> gfp b x.
Proof.
  intros.
  step.
  unstep.
  step in H.
  unstep in H.
  easy.
Qed.

Goal forall (R : Chain b) x, elem R x -> elem R x.
Proof.
  intros.
  step.
  (* Note: we cannot unstep, we cannot step in the hypothesis *)
  Fail unstep.                  (* duly failing *)
Abort.

(* [step] goes through quantifiers, implications and conjunctions,
   like [coinduction] while hypotheses are left untouched
   (the patterns below use [body] explicitly, since Ltac patterns do not
   insert the coercion from [mon X] to functions) *)
Goal forall x, gfp b x -> gfp b x /\ forall y, x = y -> gfp b y.
Proof.
  step.
  lazymatch goal with
  |- forall x, gfp b x -> body b (gfp b) x /\ forall y, x = y -> body b (gfp b) y => idtac
  end.
Abort.

Goal forall (R : Chain b) x, elem R x -> elem R x /\ elem R x.
Proof.
  intros R.
  step.
  lazymatch goal with
  |- forall x, elem R x -> body b (elem R) x /\ body b (elem R) x => idtac
  end.
Abort.

(* named gfps *)
Let gfpb := gfp b.
Goal forall x, gfpb x.
Proof.
  step.
  lazymatch goal with |- forall x, body b (gfp b) x => idtac end.
Abort.

Goal True.
Proof.
  Fail step.                    (* no gfp *)
Abort.

End u.

(* [step] with two distinct relations in the conclusions *)
Section u.

Variable X : Type.
Variable b c: mon (X -> Prop).

Goal forall x, gfp b x /\ gfp c x.
Proof.
  Fail step.                    (* two gfps *)
Abort.

Goal forall (R : Chain b) x, elem R x /\ gfp b x.
Proof.
  intro R.
  Fail step.                    (* a chain element and a gfp *)
Abort.

(* failures of [step] (and of [coinduction]) can be caught by Ltac,
   including those raised while parsing the goal; downstream libraries rely
   on this, e.g., with [try step] or [first [step | ...]] *)
Variable R : X -> Prop.
Goal forall x, b R x.
Proof.
  intro x.
  try step.                     (* no gfp *)
  try (coinduction S H).
  first [step | idtac].
  lazymatch goal with |- body b R x => idtac end.
Abort.

Goal forall x, gfp b x /\ x = x.
Proof.
  try step.                     (* [x = x] is not a gfp *)
  lazymatch goal with |- forall x, gfp b x /\ x = x => idtac end.
Abort.

Goal forall x, gfp b x /\ gfp c x.
Proof.
  step || idtac.                (* two gfps *)
  lazymatch goal with |- forall x, gfp b x /\ gfp c x => idtac end.
Abort.

(* [step] keeps a section hypothesis shadowed by [specialize] at its
   specialized type (see https://github.com/LPCIC/coq-elpi/issues/1136) *)
Hypothesis HP : forall n : nat, n = n.
Hypothesis Hb : forall x, b (gfp b) x.
Goal forall x, gfp b x.
Proof.
  specialize (HP 0).
  step.
  Fail pose proof (HP 1) as H1.
  apply Hb.
Qed.

End u.


(** gfp in hypotheses  *)
Section u.

Variable X : Type.
Variable b c: mon (X -> Prop).

Goal forall x, gfp b x -> gfp b x.
Proof.
  coinduction P H.    (* note how the gfp is kept in the hypothesis *)
Abort.

Goal forall x, gfp b x -> gfp c x.
Proof.
  coinduction P H.  
Abort.

End u.

(** named gfps  *)
Section m.

Variable X : Type.
Variable b c: mon (X -> Prop).
Let gfpb := gfp b.
Goal forall x, gfpb x.
Proof.
  coinduction P H.
Abort.

Goal forall x, gfp b x /\ gfpb x.
Proof.
  coinduction P H.
Abort.

Goal forall x, gfpb x /\ gfp c x.
Proof.
  intro.
  Fail coinduction P H.         (* duly failing: two gfps *)
Abort.

Goal forall x, gfpb x /\ True.
Proof.
  intro.
  Fail coinduction P H.         (* duly failing: True is not a gfp *)
Abort.

End m.

(** parametric named gfps *)
Section s.  
  Variable W : Type -> Type.
  Variable b : forall {X}, mon (W X -> W X -> Prop).  
  Let bisim {X} := gfp (@b X).
  Variable X: Type.

  Goal forall t u, @bisim X t u.
  Proof.
    coinduction r cih.
  Abort.
End s.

(** dependent+parametric+named *)
Section s.  
  Variable T: nat -> Type.
  Variable f: forall n, T n.
  Variable b: forall {X}, mon (forall n, list X -> T n -> T (n+n) -> Prop).
  Let bisim {X} := gfp (@b X).
  Variable X: Type.

  Goal forall n l t u, @bisim X n l t u.
  Proof.
    coinduction r cih.
  Abort.
End s.

(** indexed *)
Section i.
  Variable T : Type.
  (* The endo itself depends on a value
     Use case in itrees: flags enable/disable rules so that strong, weak and expansions are defined at once.
   *)
  Variable b : bool -> mon (T -> T -> Prop).
  Definition bisim flag := gfp (b flag).
  Definition sbisim := bisim false.
  Definition wbisim := bisim true.

  Goal forall t u, bisim true t u.
  Proof.
    coinduction r cih.
  Abort.

  Goal forall t u, wbisim t u.
  Proof.
    coinduction r cih.
  Abort.

  Goal forall flag t u, bisim flag t u.
  Proof.
    Fail coinduction r cih.     (* duly failing: flag should be fixed and introduced first *)
    intro flag.
    coinduction r cih.
  Abort.
End i.

(** Naming relations *)
Section n.

  Variable T : Type.
  Definition prop := Prop.
  Definition pred B := B -> prop.
  Definition rel A B := A -> pred B.

  Variable b : mon (rel T T).

  Goal forall t u, gfp b t u.
  Proof.
    coinduction r cih.
  Abort.
    
End n.

(** bad arities *)
Section n.

  Variables (L: CompleteLattice Type).
  Variable b : mon (nat -> Type).

  Goal forall n: nat, gfp b n.
  Proof.
    Fail coinduction r cih.
  Abort.
    
End n.

(** hypotheses shadowing a section variable (e.g., after [specialize]) are
    kept in the new goals, rather than replaced by the section variable *)
Section shadow.

  Variable b : mon (nat -> Prop).
  Variable s : mon (nat -> nat -> Prop).
  Hypothesis HP : forall n : nat, n = n.
  Hypothesis Hb : forall (R : Chain b) n, b `R n.

  Goal forall n, gfp b n.
  Proof.
    specialize (HP 0).
    coinduction R H.
    Fail pose proof (HP 1).
  Abort.

  Goal forall R : Chain b, `R 0.
  Proof.
    intro R. specialize (HP 0).
    accumulate H.
    Fail pose proof (HP 1).
    apply Hb.
  Qed.                          (* used to fail here: the proof term was ill-typed *)

  Abbreviation b' := (cap s (converse ° s ° converse)).
  Goal forall n m, gfp b' n m.
  Proof.
    specialize (HP 0).
    coinduction R H.
    symmetric.
    Fail pose proof (HP 1).
  Abort.

End shadow.

(** [tower induction] *)
From Stdlib Require Import Morphisms.
Section tower_induction.

  Variable b : mon (nat -> nat -> Prop).

  (* the chain must be in the context *)
  Goal forall (c : Chain b), elem c 4 5 -> elem c 5 6.
  Proof.
    Fail tower induction.
    intro c.
    tower induction.
    lazymatch goal with
    |- (elem c 4 5 -> elem c 5 6) -> body b (elem c) 4 5 -> body b (elem c) 5 6 => idtac
    end.
    intros CIH Hb.
    lazymatch goal with |- body b (elem c) 5 6 => idtac end.
  Abort.

  (* quantifiers, conjunctions, implications, premises with or without
     the chain; names are preserved *)
  Goal forall (c : Chain b), forall n m, n = m -> (elem c n m -> elem c m n) /\ forall k, elem c k k.
  Proof.
    intro c.
    tower induction.
    lazymatch goal with
    |- (forall n m, n = m -> (elem c n m -> elem c m n) /\ forall k, elem c k k) ->
       forall n' m', n' = m' -> (body b (elem c) n' m' -> body b (elem c) m' n') /\
                            forall k', body b (elem c) k' k' => idtac
    end.
  Abort.

  (* gfps in premises are left untouched *)
  Goal forall (c : Chain b) n m, gfp b n m -> elem c m n.
  Proof.
    intro c.
    tower induction.
    lazymatch goal with
    |- (forall n m, gfp b n m -> elem c m n) -> forall n' m', gfp b n' m' -> body b (elem c) m' n' => idtac
    end.
  Abort.

  (* definitions such as [Proper], [respectful], [flip], [impl] and [iff]
     are unfolded *)
  Variable Q : nat -> nat -> Prop.
  Goal forall (c : Chain b), Proper (Q ==> Q ==> Basics.flip Basics.impl) (elem c).
  Proof.
    intro c.
    tower induction.
    intros IH x y Hxy x' y' Hxy' H.
    lazymatch goal with |- body b (elem c) x x' => idtac end.
  Abort.
  Goal forall (c : Chain b), Proper (Q ==> Q ==> iff) (elem c).
  Proof.
    intro c.
    tower induction.
    intros IH x y Hxy x' y' Hxy'. split; intro H.
    - lazymatch goal with |- body b (elem c) y y' => idtac end. admit.
    - lazymatch goal with |- body b (elem c) x x' => idtac end. admit.
  Abort.

  (* several chains *)
  Goal forall (c d : Chain b), elem c 4 5.
  Proof.
    intros c d.
    Fail tower induction.
    tower induction with c.
    lazymatch goal with |- elem c 4 5 -> body b (elem c) 4 5 => idtac end.
  Abort.

  (* failures, which can be caught *)
  Goal forall (c : Chain b), elem c 4 5 -> 4 = 5.
  Proof.
    intro c.
    Fail tower induction.     (* conclusion not about the chain *)
    try tower induction.
  Abort.
  Goal forall (c : Chain b), body b (elem c) 4 5.
  Proof.
    intro c.
    Fail tower induction.     (* conclusion not about the chain itself *)
  Abort.
  Goal forall (c : Chain b), (forall n, elem c n n -> elem c n (S n)) -> elem c 4 5.
  Proof.
    intro c.
    tower induction.          (* premises may contain any [T] formula *)
  Abort.
  Goal forall (c : Chain b), (body b (elem c) 4 5 -> elem c 4 5).
  Proof.
    intro c.
    Fail tower induction.     (* premise not about the chain itself *)
  Abort.

  (* the old chain is kept when hypotheses mention it *)
  Goal forall (c : Chain b), elem c 1 2 -> elem c 4 5.
  Proof.
    intros c H.
    tower induction.
    lazymatch goal with |- forall c': Chain b, elem c' 4 5 -> body b (elem c') 4 5 => idtac end.
  Abort.

  (* the obtained goal is enough to conclude *)
  Hypothesis Hb : forall (c : Chain b) n, (elem c n n -> elem c n (S n)) -> body b (elem c) n n -> body b (elem c) n (S n).
  Goal forall (c : Chain b) n, elem c n n -> elem c n (S n).
  Proof.
    intro c.
    tower induction.
    intros IH n. apply Hb, IH.
  Qed.

End tower_induction.

(** [tower induction] at a dependent arity, with premises sharing
    binders with the conclusion (up-to bind) *)
Section tower_induction_bind.
  Context {T : Type -> Type} {X Y X' Y': Type}.
  Variable RR : X -> Y -> Prop.
  Variable RR' : X' -> Y' -> Prop.
  Variable b : mon (forall (X Y : Type) (RR' : X -> Y -> Prop) (x : T X) (y : T Y), Prop).
  Variable bind : forall {A B} (a : T A) (k : A -> T B), T B.

  Lemma up_to_bind_chain (c : Chain b) : forall (x : T X) (y : T Y) (k1 : X -> T X') (k2 : Y -> T Y'),
    elem c X Y RR x y ->
    (forall x' y', RR x' y' -> elem c X' Y' RR' (k1 x') (k2 y')) ->
    elem c X' Y' RR' (bind x k1) (bind y k2).
  Proof.
    tower induction.
    intros IH x y k1 k2 Hxy Hk.
    lazymatch type of Hxy with body b (elem c) X Y RR x y => idtac end.
    lazymatch type of Hk with forall x' y', RR x' y' -> body b (elem c) X' Y' RR' (k1 x') (k2 y') => idtac end.
  Abort.

  Lemma up_to_bind_mixed (c : Chain b) : forall (x : T X) (y : T Y) (k1 : X -> T X') (k2 : Y -> T Y'),
    gfp b X Y RR x y ->
    (forall x' y', RR x' y' -> elem c X' Y' RR' (k1 x') (k2 y')) ->
    elem c X' Y' RR' (bind x k1) (bind y k2).
  Proof.
    tower induction.
    intros IH x y k1 k2 Hxy Hk.
    lazymatch type of Hxy with gfp b X Y RR x y => idtac end.
  Abort.
End tower_induction_bind.

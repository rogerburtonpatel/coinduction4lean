module

/-
Abstract theory of the companion
(no longer used by the tactics, which rely on tower induction).

  Coinduction All the Way Up. Damien Pous. In Proc. LICS, 2016.
  http://dx.doi.org/10.1145/2933575.2934564

Everything lives in the namespace `Coinduction.Companion`, since this file defines its own
`gfp` (as `t b ⊥`), shown to coincide with the one of `Coinduction.Tower` (`chain.gfp_tower`).
-/
public import Coinduction.Tower

@[expose] public section

namespace Coinduction.Companion

/-! ### Knaster-Tarski and compatibility -/

section s1
variable {X : Type*} [CompleteLattice X] (b : mon X)

/-! compositionality properties of compatibility -/
theorem compat_id : compat b OrderHom.id := by
  intro x
  exact le_rfl

theorem compat_comp {f g : mon X} (Hf : compat b f) (Hg : compat b g) :
    compat b (f ° g) := by
  intro x
  calc f (g (b x)) ≤ f (b (g x)) := f.mono (Hg x)
    _ ≤ b (f (g x)) := Hf _

theorem compat_b : compat b b := by
  intro x
  exact le_rfl

theorem compat_const {y : X} (h : y ≤ b y) : compat b (OrderHom.const X y) := by
  intro x
  exact h

theorem compat_sup (P : Set (mon X)) (H : ∀ f ∈ P, compat b f) : compat b (sSup P) := by
  intro x
  simp only [comp_apply, OrderHom.sSup_apply]
  apply iSup₂_le
  intro g hg
  calc g (b x) ≤ b (g x) := H g hg x
    _ ≤ b (⨆ f ∈ P, f x) := b.mono (le_iSup₂ (f := fun (f : mon X) (_ : f ∈ P) => f x) g hg)

/-! #### companion -/

/-- the companion is the largest compatible function -/
def t : mon X := sSup {f | compat b f}

theorem compat_t : compat b (t b) := by
  apply compat_sup
  intro f hf
  exact hf

/-! #### Knaster-Tarski -/

/-- we show that `t ⊥` is the greatest fixpoint of `b` (Theorem 3.3), whence this definition -/
def gfp : X := t b ⊥

/-- `gfp` is a post-fixpoint -/
theorem gfp_pfp : gfp b ≤ b (gfp b) := by
  calc t b ⊥ ≤ t b (b ⊥) := (t b).mono bot_le
    _ ≤ b (t b ⊥) := compat_t b ⊥

theorem leq_t {f : mon X} (h : compat b f) : f ≤ t b := le_sSup h

/-- and actually the greatest one -/
theorem leq_gfp {y : X} (h : y ≤ b y) : y ≤ gfp b := by
  have hy : OrderHom.const X y ≤ t b := leq_t b (compat_const b h)
  exact hy ⊥

/-- thus a fixpoint, as in Knaster-Tarski's proof -/
theorem gfp_fp : gfp b = b (gfp b) := by
  apply le_antisymm (gfp_pfp b)
  apply leq_gfp
  exact b.mono (gfp_pfp b)

/-! more properties about `t` (Lemma 3.2) -/
theorem id_t : OrderHom.id ≤ t b := leq_t b (compat_id b)
theorem b_t : b ≤ t b := leq_t b (compat_b b)

theorem tt_t : t b ° t b ≤ t b := by
  apply leq_t
  exact compat_comp b (compat_t b) (compat_t b)

theorem ft_t {f : mon X} (h : f ≤ t b) : f ° t b ≤ t b := by
  calc f ° t b ≤ t b ° t b := comp_leq h le_rfl
    _ ≤ t b := tt_t b

theorem t_idem : t b ° t b = t b := by
  apply le_antisymm (tt_t b)
  calc t b = OrderHom.id ° t b := rfl
    _ ≤ t b ° t b := comp_leq (id_t b) le_rfl

/-- 'guarded companion', convenient for expressing the `coinduction` and `accumulate` rules -/
def bt : mon X := b ° t b

theorem bt_t : bt b ≤ t b := ft_t b (b_t b)

theorem fbt_bt {f : mon X} (h : f ≤ t b) : f ° bt b ≤ bt b := by
  intro x
  calc f (b (t b x)) ≤ t b (b (t b x)) := h _
    _ ≤ b (t b (t b x)) := compat_t b _
    _ ≤ b (t b x) := b.mono (tt_t b x)

/-! to sum up: `gfp = t ⊥ = t gfp ≤ t x` (Corollary 3.4) -/
theorem t_gfp : t b (gfp b) = gfp b := by
  have h := t_idem b
  exact congrArg (· ⊥) h

theorem gfp_t (x : X) : gfp b ≤ t b x := by
  apply (t b).mono
  exact bot_le

theorem gfp_bt (x : X) : gfp b ≤ bt b x := by
  calc gfp b ≤ b (gfp b) := gfp_pfp b
    _ ≤ b (t b x) := b.mono (gfp_t b x)

theorem leq_f_ft (f : mon X) : f ≤ f ° t b := by
  intro x
  exact f.mono (id_t b x)

theorem leq_f_tf (f : mon X) : f ≤ t b ° f := by
  intro x
  exact id_t b (f x)

end s1

attribute [irreducible] t

section s2
variable {X : Type*} [CompleteLattice X]

/-- `gfp` is monotone, as a function from `mon X` to `X` -/
@[gcongr] theorem gfp_leq {b b' : mon X} (hb : b ≤ b') : gfp b ≤ gfp b' := by
  apply leq_gfp
  calc gfp b ≤ b (gfp b) := gfp_pfp b
    _ ≤ b' (gfp b) := hb _

variable (b : mon X)

/-- `t` is intended to be used as an up-to technique, to play with `b' = b ° t` rather than
just `b`. Iterating this idea does not give anything new (Equation 11). -/
theorem stagnate_t : t b = t (bt b) := by
  apply antisym'
  · apply leq_t
    intro x
    exact compat_t b _
  · intro E
    apply leq_t
    intro x
    calc t (bt b) (b x) ≤ t (bt b) (bt b x) := (t (bt b)).mono (b.mono (id_t b x))
      _ ≤ bt b (t (bt b) x) := compat_t (bt b) x
      _ ≤ b (t (bt b) (t (bt b) x)) := b.mono (E _)
      _ ≤ b (t (bt b) x) := b.mono (tt_t (bt b) x)

/-- as a corollary, `b ° t` is a valid enhancement of `b` (Theorem 3.6) -/
theorem enhanced_gfp : gfp b = gfp (bt b) := by
  unfold gfp
  rw [← stagnate_t]

/-- and we get a unique enhanced coinduction principle -/
theorem coinduction {x : X} (h : x ≤ bt b x) : x ≤ gfp b := by
  rw [enhanced_gfp]
  exact leq_gfp _ h

end s2

/-! ### Compatibility up-to: second order reasoning -/

section s3
variable {X : Type*} [CompleteLattice X] (b : mon X)

/-- a function whose post-fixpoints are the compatible functions (Definition 6.1) -/
def B : mon (mon X) where
  toFun g := sSup {f | f ° b ≤ b ° g}
  monotone' := by
    intro g g' hg
    apply sSup_le_sSup
    intro f hf
    exact hf.trans (comp_leq le_rfl hg)

/-- Lemma 6.2 -/
theorem B_spec (f g : mon X) : f ≤ B b g ↔ f ° b ≤ b ° g := by
  constructor
  · intro H x
    calc f (b x) ≤ B b g (b x) := H (b x)
      _ ≤ b (g x) := by
        show (sSup {f | f ° b ≤ b ° g} : mon X) (b x) ≤ _
        rw [OrderHom.sSup_apply]
        apply iSup₂_le
        intro h hh
        exact hh x
  · intro H
    exact le_sSup H

theorem Bfb (f : mon X) : B b f ° b ≤ b ° f := by
  rw [← B_spec]

/-- the companion of `b` is the greatest fixpoint of `B` -/
theorem companion_gfp : t b = gfp (B b) := by
  apply le_antisymm
  · apply leq_gfp
    rw [B_spec]
    exact compat_t b
  · apply leq_t
    show gfp (B b) ° b ≤ b ° gfp (B b)
    rw [← B_spec]
    exact gfp_pfp (B b)

/-- `T` is the companion of `B` -/
def T : mon (mon X) := t (B b)
def bT (f : mon X) : mon X := b ° T b f

set_option linter.dupNamespace false in
/-- corresponding second-order coinduction principle -/
theorem Coinduction {f : mon X} (h : f ° b ≤ bT b f) : f ≤ t b := by
  rw [companion_gfp]
  apply coinduction (B b)
  show f ≤ B b (T b f)
  rw [B_spec]
  exact h

/-! #### properties of the second order companion (Proposition 6.4) -/

/-- the squaring function -/
def csquare : mon (mon X) where
  toFun f := f ° f
  monotone' := by
    intro f g h
    exact comp_leq h h

/-- the squaring function is compatible for `B` (Lemma 6.3) -/
theorem compat_csquare : compat (B b) csquare := by
  intro f
  show B b f ° B b f ≤ B b (f ° f)
  rw [B_spec]
  intro x
  calc B b f (B b f (b x)) ≤ B b f (b (f x)) := (B b f).mono (Bfb b f x)
    _ ≤ b (f (f x)) := Bfb b f _

/-- so is the constant-to-identity function -/
theorem compat_constid : compat (B b) (OrderHom.const (mon X) OrderHom.id) := by
  intro f
  show OrderHom.id ≤ B b OrderHom.id
  rw [B_spec]
  exact le_rfl

/-- thus `T f` is always an idempotent function -/
theorem TT_T (f : mon X) : T b f ° T b f ≤ T b f := by
  have h := ft_t (B b) (leq_t (B b) (compat_csquare b))
  exact h f

theorem id_T (f : mon X) : OrderHom.id ≤ T b f := by
  have h := ft_t (B b) (leq_t (B b) (compat_constid b))
  exact h f

theorem T_idem (f : mon X) : T b f ° T b f = T b f := by
  apply le_antisymm (TT_T b f)
  calc T b f = OrderHom.id ° T b f := rfl
    _ ≤ T b f ° T b f := comp_leq (id_T b f) le_rfl

/-! `T f` always contains `f`, `t`, `b`, and `gfp b` -/
theorem f_Tf (f : mon X) : f ≤ T b f := id_t (B b) f

theorem t_T (f : mon X) : t b ≤ T b f := by
  rw [companion_gfp]
  exact gfp_t (B b) f

theorem bt_bT (f : mon X) : bt b ≤ bT b f := by
  apply comp_leq le_rfl
  exact t_T b f

theorem b_T (f : mon X) : b ≤ T b f := by
  calc b ≤ t b := b_t b
    _ ≤ T b f := t_T b f

theorem bT_T (f : mon X) : bT b f ≤ T b f := by
  calc b ° T b f ≤ T b f ° T b f := comp_leq (b_T b f) le_rfl
    _ ≤ T b f := TT_T b f

theorem bt_T (f : mon X) : bt b ≤ T b f := by
  calc bt b ≤ t b := bt_t b
    _ ≤ T b f := t_T b f

theorem gfp_bT (f : mon X) (x : X) : gfp b ≤ bT b f x := by
  calc gfp b ≤ bt b x := gfp_bt b x
    _ ≤ bT b f x := bt_bT b f x

theorem gfp_T (f : mon X) (x : X) : gfp b ≤ T b f x := by
  calc gfp b ≤ t b x := gfp_t b x
    _ ≤ T b f x := t_T b f x

/-! helpers, to extract components out of `T` -/
theorem fT_T_ {f g : mon X} (h : f ≤ T b g) : f ° T b g ≤ T b g := by
  calc f ° T b g ≤ T b g ° T b g := comp_leq h le_rfl
    _ ≤ T b g := TT_T b g

theorem fTf_Tf (f : mon X) : f ° T b f ≤ T b f := by
  apply fT_T_
  exact f_Tf b f

theorem fT_T {f : mon X} (h : f ≤ t b) (g : mon X) : f ° T b g ≤ T b g := by
  apply fT_T_
  exact h.trans (t_T b g)

theorem Tf_T {f g : mon X} (h : f ≤ T b g) : T b g ° f ≤ T b g := by
  calc T b g ° f ≤ T b g ° T b g := comp_leq le_rfl h
    _ ≤ T b g := TT_T b g

theorem Cancel {f g : mon X} {x y : X} (hf : f ≤ T b g) (hx : x ≤ T b g y) :
    f x ≤ T b g y := by
  calc f x ≤ f (T b g y) := f.mono hx
    _ ≤ T b g y := fT_T_ b hf y

theorem fbT_bT {f : mon X} (h : f ≤ t b) (g : mon X) : f ° bT b g ≤ bT b g := by
  intro x
  calc f (b (T b g x)) ≤ t b (b (T b g x)) := h _
    _ ≤ b (t b (T b g x)) := compat_t b _
    _ ≤ b (T b g x) := b.mono (fT_T b le_rfl g x)

/-- `T f R` is always of the shape `t _` -/
theorem T_tT (f : mon X) : T b f = t b ° T b f := by
  apply le_antisymm
  · intro x
    exact id_t b (T b f x)
  · calc t b ° T b f ≤ T b f ° T b f := comp_leq (t_T b f) le_rfl
      _ ≤ T b f := TT_T b f

/-- `bt R` is always of the shape `t _` -/
theorem bt_tbt : bt b = t b ° bt b := by
  apply le_antisymm
  · intro x
    exact id_t b (bt b x)
  · exact fbt_bt b le_rfl

/-! we can thus transfer universal properties of `t` to `bt`, `T`, and `bT` -/
theorem Pt_PTf {P : X → Prop} (H : ∀ R, P (t b R)) (f : mon X) (R : X) : P (T b f R) := by
  rw [T_tT]
  exact H _

theorem Pt_Pbt {P : X → Prop} (H : ∀ R, P (t b R)) (R : X) : P (bt b R) := by
  rw [bt_tbt]
  exact H _

theorem Pt_PbTf {P : X → Prop} (H : ∀ R, P (t b R)) (f : mon X) (R : X) : P (bT b f R) := by
  show P (b (T b f R))
  rw [T_tT]
  exact Pt_Pbt b H _

/-! ### Parametric coinduction: the accumulation rule -/

def xaccumulate (y x : X) : mon X where
  toFun z := sup' (fun _ : Unit => x ≤ z) (fun _ => y)
  monotone' := by
    intro z z' hz
    apply sup_leq
    · intro _ h
      exact h.trans hz
    · intro _
      exact le_rfl

/-- Theorem 10.2 -/
theorem accumulate {y x : X} (H : y ≤ bt b (x ⊔ y)) : y ≤ t b x := by
  let f := xaccumulate y x
  have E : y ≤ f x := eleq_xsup _ _ () y le_rfl le_rfl
  have F : f ≤ t b := by
    apply Coinduction
    intro z
    apply (sup_spec _ _ _).2
    intro _ Hxz
    have hx : x ≤ T b f z := Hxz.trans (b_T b f z)
    have hy : y ≤ T b f z := by
      calc y ≤ f x := E
        _ ≤ f (b z) := f.mono Hxz
        _ ≤ T b f z := Cancel b (f_Tf b f) (b_T b f z)
    calc y ≤ b (t b (x ⊔ y)) := H
      _ ≤ b (T b f z) := b.mono (Cancel b (t_T b f) (sup_le hx hy))
  calc y ≤ f x := E
    _ ≤ t b x := F x

end s3

attribute [irreducible] B

/-! ### Symmetry arguments -/

section symmetry
variable {X : Type*} [CompleteLattice X] {i : mon X} [Involution i]

theorem compat_if_fi {f : mon X} (H : compat i f) : compat f i := by
  intro x
  show i (f x) ≤ f (i x)
  rw [switch]
  calc f x = f (i (i x)) := by rw [invol']
    _ ≤ i (f (i x)) := H (i x)

/-! `b` is assumed to be of the shape `s ⊓ (i ° s ° i)`, recorded by `Symmetrical i b s` -/
variable {b s : mon X} [Symmetrical i b s]
include s

/-- `i` is compatible -/
theorem compat_invol : compat b i := invol_compat

/-- thus below `t` -/
theorem invol_t : i ≤ t b := leq_t b compat_invol

/-- reasoning by symmetry at the first level -/
theorem by_symmetry {x y : X} (Hx : i x ≤ x) (Hxy : x ≤ s (t b y)) : x ≤ bt b y := by
  have it : i (t b y) = t b y := by
    rw [← invol_fixed]
    calc i (t b y) ≤ t b (t b y) := invol_t (s := s) _
      _ ≤ t b y := tt_t b y
  show x ≤ b (t b y)
  rw [symmetrical_apply (i := i) (s := s), it]
  apply le_inf Hxy
  rw [← switch]
  exact Hx.trans Hxy

/-- reasoning by symmetry at the second level -/
theorem by_Symmetry {f g : mon X} (Hf : compat i f) (Hfg : f ° b ≤ s ° T b g) :
    f ° b ≤ bT b g := by
  intro x
  have iT : i ≤ T b g := (invol_t (s := s)).trans (t_T b g)
  have Ti : ∀ y, T b g (i y) ≤ i (T b g y) := by
    intro y
    rw [← switch]
    calc i (T b g (i y)) ≤ T b g (T b g (i y)) := iT _
      _ ≤ T b g (i y) := TT_T b g _
      _ ≤ T b g (T b g y) := (T b g).mono (iT y)
      _ ≤ T b g y := TT_T b g y
  show f (b x) ≤ b (T b g x)
  rw [symmetrical_apply (i := i) (s := s) (T b g x)]
  apply le_inf (Hfg x)
  rw [← switch]
  calc i (f (b x)) ≤ f (i (b x)) := compat_if_fi Hf _
    _ ≤ f (b (i x)) := f.mono (compat_invol (s := s) x)
    _ ≤ s (T b g (i x)) := Hfg (i x)
    _ ≤ s (i (T b g x)) := s.mono (Ti x)

end symmetry

/-! ### Proof system -/

section proof_system
variable {X : Type*} [CompleteLattice X] (b : mon X)

theorem rule_init {y : X} (h : y ≤ t b ⊥) : y ≤ gfp b := h

theorem rule_done {y x : X} (h : y ≤ x) : y ≤ t b x := by
  calc y ≤ x := h
    _ ≤ t b x := id_t b x

theorem rule_upto {f : mon X} {y x : X} (hf : f ≤ t b) (hy : y ≤ f (t b x)) :
    y ≤ t b x := by
  calc y ≤ f (t b x) := hy
    _ ≤ t b x := ft_t b hf x

theorem rule_coind {y x : X} (h : y ≤ bt b (x ⊔ y)) : y ≤ t b x := accumulate b h

end proof_system

/-! ### Coincidence of the greatest respectful and the greatest compatible -/

namespace respectful
variable {X : Type*} [CompleteLattice X] (b : mon X)

/-- respectful functions are the functions compatible with `b ⊓ id` -/
abbrev b' : mon X := b ⊓ OrderHom.id

theorem b_b't : b ≤ b' b ° t b := by
  intro x
  apply le_inf
  · exact b.mono (id_t b x)
  · exact b_t b x

/-- Proposition 9.1 -/
theorem t_t' : t b = t (b' b) := by
  apply antisym'
  · apply leq_t
    intro x
    calc t b (b x ⊓ x) ≤ t b (b x) := (t b).mono inf_le_left
      _ ≤ b (t b x) := compat_t b x
      _ ≤ b' b (t b (t b x)) := b_b't b _
      _ ≤ b' b (t b x) := (b' b).mono (tt_t b x)
  · intro E
    apply leq_t
    intro x
    calc t (b' b) (b x) ≤ t (b' b) (b' b (t b x)) := (t (b' b)).mono (b_b't b x)
      _ ≤ b' b (t (b' b) (t b x)) := compat_t (b' b) _
      _ ≤ b' b (t (b' b) (t (b' b) x)) := (b' b).mono ((t (b' b)).mono (E x))
      _ ≤ b' b (t (b' b) x) := (b' b).mono (tt_t (b' b) x)
      _ ≤ b (t (b' b) x) := inf_le_left

theorem bt_b't : b ° t b = b' b ° t b := by
  apply le_antisymm
  · intro x
    calc b (t b x) ≤ b' b (t b (t b x)) := b_b't b _
      _ ≤ b' b (t b x) := (b' b).mono (tt_t b x)
  · intro x
    exact inf_le_left

theorem B'S_BS (S : mon (mon X)) (hS : S = T b ∨ S = T (b' b)) (g : mon X) :
    B (b' b) (S g) = B b (S g) := by
  have tS : t b ° S g ≤ S g := by
    rcases hS with rfl | rfl
    · exact fT_T b le_rfl g
    · rw [t_t']
      exact fT_T (b' b) le_rfl g
  have St : S g ° t b ≤ S g := by
    rcases hS with rfl | rfl
    · exact Tf_T b (t_T b g)
    · rw [t_t']
      exact Tf_T (b' b) (t_T (b' b) g)
  have key : ∀ f : mon X, f ° b' b ≤ b' b ° S g ↔ f ° b ≤ b ° S g := by
    intro f
    constructor
    · intro H x
      calc f (b x) ≤ f (b' b (t b x)) := f.mono (b_b't b x)
        _ ≤ b' b (S g (t b x)) := H _
        _ ≤ b' b (S g x) := (b' b).mono (St x)
        _ ≤ b (S g x) := inf_le_left
    · intro H x
      calc f (b x ⊓ x) ≤ f (b x) := f.mono inf_le_left
        _ ≤ b (S g x) := H x
        _ ≤ b' b (t b (S g x)) := b_b't b _
        _ ≤ b' b (S g x) := (b' b).mono (tS x)
  apply from_below
  intro f
  rw [B_spec, B_spec]
  exact key f

/-- Proposition 9.2 -/
theorem T'_T : T (b' b) = T b := by
  apply le_antisymm
  · apply leq_t (B b)
    intro f
    calc T (b' b) (B b f) ≤ T (b' b) (B b (T (b' b) f)) :=
          (T (b' b)).mono ((B b).mono (f_Tf (b' b) f))
      _ = T (b' b) (B (b' b) (T (b' b) f)) := by rw [B'S_BS b _ (Or.inr rfl)]
      _ ≤ B (b' b) (T (b' b) (T (b' b) f)) := compat_t (B (b' b)) _
      _ ≤ B (b' b) (T (b' b) f) := (B (b' b)).mono (tt_t (B (b' b)) f)
      _ = B b (T (b' b) f) := B'S_BS b _ (Or.inr rfl) f
  · apply leq_t (B (b' b))
    intro f
    calc T b (B (b' b) f) ≤ T b (B (b' b) (T b f)) := (T b).mono ((B (b' b)).mono (f_Tf b f))
      _ = T b (B b (T b f)) := by rw [B'S_BS b _ (Or.inl rfl)]
      _ ≤ B b (T b (T b f)) := compat_t (B b) _
      _ ≤ B b (T b f) := (B b).mono (tt_t (B b) f)
      _ = B (b' b) (T b f) := (B'S_BS b _ (Or.inl rfl) f).symm

theorem B'T'_BT : B (b' b) ° T (b' b) = B b ° T b := by
  rw [T'_T]
  apply OrderHom.ext
  funext f
  exact B'S_BS b _ (Or.inl rfl) f

-- note that `B ≠ B'` in general

end respectful

attribute [irreducible] T

/-! ### Characterisation of Hur et al.'s function `G` using the companion -/

namespace paco
variable {X : Type*} [CompleteLattice X]

def g (b : mon X) (x : X) : mon X where
  toFun y := b (x ⊔ y)
  monotone' := by
    intro y y' h
    exact b.mono (sup_le_sup_left h x)

def G (b : mon X) : mon X where
  toFun x := gfp (g b x)
  monotone' := by
    intro x x' h
    apply gfp_leq
    intro y
    exact b.mono (sup_le_sup_right h y)

variable (b : mon X)

/-- Theorem 10.1 -/
theorem G_bt : G (bt b) = bt b := by
  have E : G (bt b) ≤ t b := by
    intro x
    apply rule_coind
    exact (gfp_fp (g (bt b) x)).le
  apply le_antisymm
  · intro x
    show gfp (g (bt b) x) ≤ b (t b x)
    rw [gfp_fp]
    apply b.mono
    calc t b (x ⊔ gfp (g (bt b) x)) ≤ t b (t b x) := (t b).mono (sup_le (id_t b x) (E x))
      _ ≤ t b x := tt_t b x
  · intro x
    apply leq_gfp
    exact b.mono ((t b).mono le_sup_left)

/-- i.e., `bt = t ° bt` -/
theorem G_upto : G (bt b) = t b ° G (bt b) := by
  rw [G_bt]
  exact bt_tbt b

-- note: `t ° b < bt = t ° bt < t`

end paco

/-! ### Properties of the companion w.r.t. the final chain -/

namespace chain
variable {X : Type*} [CompleteLattice X] (b : mon X)

/-- the greatest fixpoints as defined here and in `Coinduction.Tower` necessarily coincide -/
theorem gfp_tower : Companion.gfp b = Coinduction.gfp b := by
  apply le_antisymm
  · exact Coinduction.leq_gfp (Companion.gfp_pfp b)
  · exact Companion.leq_gfp b Coinduction.gfp_pfp

/-- the companion preserves all elements of the final chain -/
theorem t_chain (x : Chain b) : t b x ≤ x := compat_chain x (t b) (compat_t b)

/-! characterisation of the companion via the final chain -/
def C_ (x s : X) : Prop := C b s ∧ x ≤ s
def t'_ (x : X) : X := sInf {s | C_ b x s}

theorem t'_mon : Monotone (t'_ b) := by
  intro x y h
  apply le_sInf
  rintro s ⟨Cs, E⟩
  apply sInf_le
  exact ⟨Cs, h.trans E⟩

def t' : mon X := ⟨t'_ b, t'_mon b⟩

theorem id_t' (x : X) : x ≤ t' b x := by
  apply le_sInf
  intro s hs
  exact hs.2

theorem Ct' (x : X) : C b (t' b x) := by
  apply C.inf
  intro s hs
  exact hs.1

theorem compat_t' : t' b ° b ≤ b ° t' b := by
  intro x
  apply sInf_le
  exact ⟨C.b (Ct' b x), b.mono (id_t' b x)⟩

theorem tt' : t b = t' b := by
  apply le_antisymm
  · intro x
    calc t b x ≤ t b (t' b x) := (t b).mono (id_t' b x)
      _ ≤ t' b x := t_chain b ⟨_, Ct' b x⟩
  · exact leq_t b (compat_t' b)

/-- characterisation of the functions below the companion, via the final chain -/
theorem leq_t' (f : mon X) : f ≤ t b ↔ ∀ x : Chain b, f x ≤ x := by
  constructor
  · intro E x
    calc f x ≤ t b x := E x
      _ ≤ x := t_chain b x
  · intro H x
    calc f x ≤ f (t' b x) := f.mono (id_t' b x)
      _ ≤ t' b x := H ⟨_, Ct' b x⟩
      _ = t b x := by rw [tt']

theorem Ct (x : X) : ∃ tx, C b tx ∧ tx = t b x := by
  refine ⟨t' b x, Ct' b x, ?_⟩
  rw [tt']

theorem Cflat {c : X} (hc : C b c) : c = inf' (fun d => C b d ∧ c ≤ b d) b := by
  apply le_antisymm
  · rw [inf_spec]
    intro d hd
    exact hd.2
  induction hc with
  | @b c0 hc0 _ =>
    exact eleq_infx _ _ c0 _ ⟨hc0, le_rfl⟩ le_rfl
  | inf T _ ih =>
    apply le_sInf
    intro c hc
    calc inf' (fun d => C b d ∧ sInf T ≤ b d) b ≤ inf' (fun d => C b d ∧ c ≤ b d) b := by
          apply inf_leq
          · rintro d ⟨Cd, h⟩
            exact ⟨Cd, (sInf_le hc).trans h⟩
          · intro d
            exact le_rfl
      _ ≤ c := ih c hc

/-! #### additivity of the companion (using classical logic) -/

omit [CompleteLattice X] in
theorem choose (P A B : X → Prop) (H : ∀ x, P x → A x ∨ B x) :
    (∃ x, P x ∧ B x) ∨ (∀ x, P x → A x) := by
  by_cases h : ∃ x, P x ∧ B x
  · left
    exact h
  · right
    intro x Px
    rcases H x Px with Ax | Bx
    · exact Ax
    · exact absurd ⟨x, Px, Bx⟩ h

theorem C_linear {x y : X} (Cx : C b x) (Cy : C b y) : x ≤ y ∨ y ≤ x := by
  induction Cx generalizing y with
  | @b x _ IH =>
    have IH' : ∀ s, C b s ∧ y ≤ b s → x ≤ s ∨ s ≤ x := by
      intro s hs
      exact IH hs.1
    rcases choose _ _ _ IH' with ⟨s, ⟨_, ys⟩, sx⟩ | F
    · right
      calc y ≤ b s := ys
        _ ≤ b x := b.mono sx
    · left
      rw [Cflat b Cy, inf_spec]
      intro s hs
      exact b.mono (F s hs)
  | inf T _ IH =>
    have IH' : ∀ a, a ∈ T → y ≤ a ∨ a ≤ y := by
      intro a ha
      exact (IH a ha Cy).symm
    rcases choose _ _ _ IH' with ⟨s, Ss, sy⟩ | F
    · left
      calc sInf T ≤ s := sInf_le Ss
        _ ≤ y := sy
    · right
      exact le_sInf F

theorem tcup (x y : X) : t b (x ⊔ y) = t b x ⊔ t b y := by
  have htt : ∀ z, t b (t' b z) ≤ t b z := by
    intro z
    rw [← tt' b]
    exact tt_t b z
  apply le_antisymm
  · have hx := id_t' b x
    have hy := id_t' b y
    rcases C_linear b (Ct' b x) (Ct' b y) with xy | yx
    · calc t b (x ⊔ y) ≤ t b (t' b y) := (t b).mono (sup_le (hx.trans xy) hy)
        _ ≤ t b y := htt y
        _ ≤ t b x ⊔ t b y := le_sup_right
    · calc t b (x ⊔ y) ≤ t b (t' b x) := (t b).mono (sup_le hx (hy.trans yx))
        _ ≤ t b x := htt x
        _ ≤ t b x ⊔ t b y := le_sup_left
  · apply sup_le
    · exact (t b).mono le_sup_left
    · exact (t b).mono le_sup_right

end chain

end Coinduction.Companion

module

/-
Utilities for working with binary relations.
-/
public import Coinduction.Tower


@[expose] public section

namespace Coinduction

/-- infima of relations, pointwise -/
@[simp] theorem rel_sInf_apply {A : Type*} {T : Set (A → A → Prop)} {x y : A} :
    sInf T x y ↔ ∀ R ∈ T, R x y := by
  simp [sInf_apply, iInf_apply, iInf_Prop_eq]

/-- binary meet of relations, pointwise -/
@[simp] theorem rel_inf_apply {A : Type*} {R S : A → A → Prop} {x y : A} :
    (R ⊓ S) x y ↔ R x y ∧ S x y := Iff.rfl

/-- binary join of relations, pointwise -/
@[simp] theorem rel_sup_apply {A : Type*} {R S : A → A → Prop} {x y : A} :
    (R ⊔ S) x y ↔ R x y ∨ S x y := Iff.rfl

/-! ### Generic definitions and results about relations -/

/-- converse function (an involution) -/
def converse {A : Type*} : mon (A → A → Prop) where
  toFun R x y := R y x
  monotone' := by
    intro R S h x y hyx
    exact h y x hyx

@[simp] theorem converse_apply {A : Type*} (R : A → A → Prop) (x y : A) :
    converse R x y = R y x := rfl

instance Involution_converse {A : Type*} : Involution (@converse A) := ⟨rfl⟩

theorem converse_sup {A : Type*} {I : Sort*} (f : I → A → A → Prop) (P : I → Prop) :
    converse (sup' P f) = sup' P (fun i => converse (f i)) := invol_sup f P

theorem converse_cup {S : Type*} (R R' : S → S → Prop) :
    converse (R ⊔ R') = converse R ⊔ converse R' := invol_cup R R'

theorem converse_cap {S : Type*} (R R' : S → S → Prop) :
    converse (R ⊓ R') = converse R ⊓ converse R' := invol_cap R R'

/-- squaring function -/
def square {A : Type*} : mon (A → A → Prop) where
  toFun R x y := ∃ z, R x z ∧ R z y
  monotone' := by
    intro R S h x y
    rintro ⟨z, hxz, hzy⟩
    exact ⟨z, h x z hxz, h z y hzy⟩

@[simp] theorem square_apply {A : Type*} (R : A → A → Prop) (x y : A) :
    square R x y = ∃ z, R x z ∧ R z y := rfl

theorem converse_square {S : Type*} (R : S → S → Prop) :
    converse (square R) = square (converse R) := by
  ext x y
  simp only [converse_apply, square_apply]
  constructor
  · rintro ⟨z, h1, h2⟩
    exact ⟨z, h2, h1⟩
  · rintro ⟨z, h1, h2⟩
    exact ⟨z, h2, h1⟩

/-! ### Properties of relations -/

/-- reflexive relations -/
def Reflexive {A : Sort*} (R : A → A → Prop) : Prop := ∀ x, R x x
/-- symmetric relations -/
def Symmetric {A : Sort*} (R : A → A → Prop) : Prop := ∀ ⦃x y⦄, R x y → R y x
/-- transitive relations -/
def Transitive {A : Sort*} (R : A → A → Prop) : Prop := ∀ ⦃x y z⦄, R x y → R y z → R x z

/-! ### Respectful functions -/

/-- `respectful R S f g` -/
def respectful {A B : Type*} (R : A → A → Prop) (S : B → B → Prop) (f g : A → B) : Prop :=
  ∀ x y, R x y → S (f x) (g y)

/-- `Proper R f` -/
def Proper {A : Type*} (R : A → A → Prop) (f : A) : Prop := R f f

section s
variable {A : Type*}

/-! helpers for proving reflexivity/symmetry/transitivity of chain elements -/
theorem inf_closed_reflexive : inf_closed (@Reflexive A) := by
  intro T hT x
  rw [rel_sInf_apply]
  intro R hR
  exact hT R hR x

theorem inf_closed_symmetric : inf_closed (@Symmetric A) := by
  intro T hT x y hxy
  rw [rel_sInf_apply] at hxy ⊢
  intro R hR
  exact hT R hR (hxy R hR)

theorem inf_closed_transitive : inf_closed (@Transitive A) := by
  intro T hT x y z hxy hyz
  rw [rel_sInf_apply] at hxy hyz ⊢
  intro R hR
  exact hT R hR (hxy R hR) (hyz R hR)

theorem inf_closed_preorder : inf_closed fun R : A → A → Prop => IsPreorder A R := by
  intro T hT
  have hrefl : Reflexive (sInf T) := by
    apply inf_closed_reflexive T
    intro R hR
    exact (hT R hR).refl
  have htrans : Transitive (sInf T) := by
    apply inf_closed_transitive T
    intro R hR x y z hxy hyz
    exact (hT R hR).trans x y z hxy hyz
  refine { refl := hrefl, trans := ?_ }
  intro x y z hxy hyz
  exact htrans hxy hyz

theorem inf_closed_equivalence : inf_closed fun R : A → A → Prop => Equivalence R := by
  intro T hT
  have hrefl : Reflexive (sInf T) := by
    apply inf_closed_reflexive T
    intro R hR
    exact (hT R hR).refl
  have hsymm : Symmetric (sInf T) := by
    apply inf_closed_symmetric T
    intro R hR x y hxy
    exact (hT R hR).symm hxy
  have htrans : Transitive (sInf T) := by
    apply inf_closed_transitive T
    intro R hR x y z hxy hyz
    exact (hT R hR).trans hxy hyz
  exact ⟨hrefl, @hsymm, @htrans⟩

variable {b : mon (A → A → Prop)}

/-- for chain elements `R`, `b R` is always a subrelation of `R` -/
theorem sub_bChain (R : Chain b) : ∀ x y, b R x y → R x y := by
  exact b_chain R
/-- for chain elements `R`, `gfp b` is always a subrelation of `R` -/
theorem sub_gfp_Chain (R : Chain b) : ∀ x y, gfp b x y → R x y := by
  exact gfp_chain R

theorem Reflexive_chain (h : ∀ R : Chain b, Reflexive (R : A → A → Prop) → Reflexive (b R)) :
    ∀ R : Chain b, Reflexive (R : A → A → Prop) :=
  tower inf_closed_reflexive h
theorem Symmetric_chain (h : ∀ R : Chain b, Symmetric (R : A → A → Prop) → Symmetric (b R)) :
    ∀ R : Chain b, Symmetric (R : A → A → Prop) :=
  tower inf_closed_symmetric h
theorem Transitive_chain
    (h : ∀ R : Chain b, Transitive (R : A → A → Prop) → Transitive (b R)) :
    ∀ R : Chain b, Transitive (R : A → A → Prop) :=
  tower inf_closed_transitive h
theorem PreOrder_chain
    (h : ∀ R : Chain b, IsPreorder A (R : A → A → Prop) → IsPreorder A (b R)) :
    ∀ R : Chain b, IsPreorder A (R : A → A → Prop) :=
  tower inf_closed_preorder h
theorem Equivalence_chain
    (h : ∀ R : Chain b, Equivalence (R : A → A → Prop) → Equivalence (b R)) :
    ∀ R : Chain b, Equivalence (R : A → A → Prop) :=
  tower inf_closed_equivalence h

/-! helpers for proving that n-ary functions preserve chain elements -/

variable (A) in
/-- `A → ... → A` with `n` arrows -/
def nfun : ℕ → Type _
  | 0 => A
  | n + 1 => A → nfun n

/-- `R ==> ... ==> R ==> S` with `n` arrows -/
def respectful_iter : (n : ℕ) → (A → A → Prop) → (A → A → Prop) → nfun A n → nfun A n → Prop
  | 0, _, S => S
  | n + 1, R, S => respectful R (respectful_iter n R S)

theorem inf_closed_respectful (n : ℕ) (f g : nfun A n) :
    inf_closed fun R => respectful_iter n R R f g := by
  induction n with
  | zero =>
    intro T hT
    exact rel_sInf_apply.2 hT
  | succ n ih =>
    intro T hT x y xy
    rw [rel_sInf_apply] at xy
    apply ih (f x) (g y) T
    intro R hR
    exact hT R hR x y (xy R hR)

theorem inf_closed_proper (n : ℕ) (f : nfun A n) :
    inf_closed fun R => Proper (respectful_iter n R R) f :=
  inf_closed_respectful n f f

theorem Proper_chain (n : ℕ) (f : nfun A n)
    (h : ∀ R : Chain b, Proper (respectful_iter n R R) f →
      Proper (respectful_iter n (b R) (b R)) f) :
    ∀ R : Chain b, Proper (respectful_iter n R R) f :=
  tower (inf_closed_proper n f) h

theorem Proper1_chain (f : A → A)
    (h : ∀ R : Chain b, (∀ x y, R x y → R (f x) (f y)) → ∀ x y, b R x y → b R (f x) (f y)) :
    ∀ R : Chain b, ∀ x y, R x y → R (f x) (f y) :=
  Proper_chain 1 f h

theorem Proper2_chain (f : A → A → A)
    (h : ∀ R : Chain b, (∀ x y, R x y → ∀ x' y', R x' y' → R (f x x') (f y y')) →
      ∀ x y, b R x y → ∀ x' y', b R x' y' → b R (f x x') (f y y')) :
    ∀ R : Chain b, ∀ x y, R x y → ∀ x' y', R x' y' → R (f x x') (f y y') :=
  Proper_chain 2 f h

/-! ### Symmetry arguments -/

section sym
variable {s : mon (A → A → Prop)} [Symmetrical converse b s]
include s

section s
variable (R : Chain b)

theorem Sym_converse : converse (R : A → A → Prop) = R := by
  exact invol_chain R

theorem Sym_biff (x y : A) : b R x y ↔ s R x y ∧ s R y x := by
  rw [symmetrical_chain (i := converse) (x := R)]
  rfl

theorem Sym_Reflexive_chain (H : Reflexive (s R)) : Reflexive (b R) := by
  intro x
  rw [Sym_biff]
  exact ⟨H x, H x⟩

theorem Sym_Transitive_chain (H : Transitive (s R)) : Transitive (b R) := by
  intro x y z h h'
  rw [Sym_biff] at h h' ⊢
  exact ⟨H h.1 h'.1, H h'.2 h.2⟩

theorem Sym_respectful_chain (n : ℕ) (f g : nfun A n)
    (H : respectful_iter n (b R) (s R) f g) (H' : respectful_iter n (b R) (s R) g f) :
    respectful_iter n (b R) (b R) f g := by
  induction n with
  | zero =>
    exact (Sym_biff R f g).2 ⟨H, H'⟩
  | succ n ih =>
    intro x y xy
    apply ih
    · exact H x y xy
    · apply H' y x
      rw [Sym_biff] at xy ⊢
      exact ⟨xy.2, xy.1⟩

theorem Sym_Proper_chain (n : ℕ) (f : nfun A n)
    (H : Proper (respectful_iter n (b R) (s R)) f) :
    Proper (respectful_iter n (b R) (b R)) f := by
  exact Sym_respectful_chain R n f f H H

end s

theorem Reflexive_symchain
    (h : ∀ R : Chain b, Reflexive (R : A → A → Prop) → Reflexive (s R)) :
    ∀ R : Chain b, Reflexive (R : A → A → Prop) := by
  apply Reflexive_chain
  intro R hR
  exact Sym_Reflexive_chain R (h R hR)

/-- this one is granted -/
theorem Symmetric_symchain : ∀ R : Chain b, Symmetric (R : A → A → Prop) := by
  intro R
  have h : (R : A → A → Prop) ≤ converse R := by rw [Sym_converse]
  intro x y hxy
  exact h x y hxy

theorem Transitive_symchain
    (h : ∀ R : Chain b, Transitive (R : A → A → Prop) → Transitive (s R)) :
    ∀ R : Chain b, Transitive (R : A → A → Prop) := by
  apply Transitive_chain
  intro R hR
  exact Sym_Transitive_chain R (h R hR)

theorem Proper_symchain (n : ℕ) (f : nfun A n)
    (h : ∀ R : Chain b, Proper (respectful_iter n R R) f →
      Proper (respectful_iter n (b R) (s R)) f) :
    ∀ R : Chain b, Proper (respectful_iter n R R) f := by
  apply Proper_chain n f
  intro R hR
  exact Sym_Proper_chain R n f (h R hR)

end sym
end s

end Coinduction

module

/-
Abstract theory of coinduction via the final chain and tower induction.

Again, we use Mathlib heavily for order-based definitions. Following the initial
Rocq strategy, `gfp` it is made irreducible after its basic properties are
established.
-/
public import Coinduction.Lattice
public import Mathlib.Order.FixedPoints


@[expose] public section

namespace Coinduction

section s
variable {X : Type*} [CompleteLattice X]

/-- inf-closed predicates -/
def inf_closed (P : X → Prop) : Prop := ∀ T : Set X, (∀ x ∈ T, P x) → P (sInf T)

theorem inf_closed_cap {P Q : X → Prop} (hP : inf_closed P) (hQ : inf_closed Q) :
    inf_closed fun x => P x ∧ Q x := by
  intro T hT
  constructor
  · apply hP T
    intro x hx
    exact (hT x hx).1
  · apply hQ T
    intro x hx
    exact (hT x hx).2

theorem inf_closed_all {A : Sort*} {P : A → X → Prop} (hP : ∀ a, inf_closed (P a)) :
    inf_closed fun x => ∀ a, P a x := by
  intro T hT a
  apply hP a T
  intro x hx
  exact hT x hx a

theorem inf_closed_impl {P Q : X → Prop} (hP : Monotone P) (hQ : inf_closed Q) :
    inf_closed fun x => P x → Q x := by
  intro T hT H
  apply hQ T
  intro x hx
  apply hT x hx
  exact hP (sInf_le hx) H

theorem inf_closed_leq (f : mon X) : inf_closed fun x => f x ≤ x := by
  intro T hT
  apply le_sInf
  intro x hx
  calc f (sInf T) ≤ f x := f.mono (sInf_le hx)
    _ ≤ x := hT x hx

variable (b : mon X)

/-! ### Final chain as an inductive predicate -/

/-- the set of all (transfinite) iterations of `b`;
although this set is (classically) a chain, we never need to know it -/
inductive C : X → Prop
  | b {x : X} : C x → C (b x)
  | inf (T : Set X) : (∀ x ∈ T, C x) → C (sInf T)

/-- a type for the elements of the chain -/
structure Chain where
  elem : X
  Celem : C b elem

attribute [coe] Chain.elem
instance : CoeOut (Chain b) X := ⟨Chain.elem⟩

variable {b}

/-- the chain is closed under `b` -/
def Chain.next (x : Chain b) : Chain b := ⟨b x, C.b x.Celem⟩
@[simp] theorem Chain.next_elem (x : Chain b) : (x.next : X) = b x := rfl

variable (b)

/-! ### The greatest fixpoint is the least element of the final chain -/

/-- the greatest fixpoint of `b`: the infimum of the tower -/
def gfp : X := sInf {x | C b x}

/-- the gfp belongs to the chain -/
def Chain.gfp : Chain b where
  elem := Coinduction.gfp b
  Celem := by
    apply C.inf
    intro x hx
    exact hx
@[simp] theorem Chain.gfp_elem : (Chain.gfp b : X) = gfp b := rfl

variable {b}

theorem gfp_prop {P : X → Prop} (h : ∀ x : Chain b, P x) : P (gfp b) := by
  exact h (Chain.gfp b)

theorem gfp_pfp : gfp b ≤ b (gfp b) := by
  apply sInf_le
  exact C.b (Chain.gfp b).Celem

/-- tower induction principle (just a rephrasing of induction on the `C` predicate) -/
theorem tower {P : X → Prop} (hinf : inf_closed P) (hb : ∀ x : Chain b, P x → P (b x)) :
    ∀ x : Chain b, P x := by
  rintro ⟨x, Cx⟩
  induction Cx with
  | b Cx ih => exact hb ⟨_, Cx⟩ ih
  | inf T _ ih => exact hinf T ih

/-- elements of the chain are closed under `b` -/
theorem b_chain : ∀ x : Chain b, b x ≤ x := by
  apply tower (inf_closed_leq b)
  intro x h
  exact b.mono h

/-- `gfp` is below all elements of the chain (by definition) -/
theorem gfp_chain (x : Chain b) : gfp b ≤ x := by
  apply sInf_le
  exact x.Celem

theorem pfp_gfp : b (gfp b) ≤ gfp b := by
  exact b_chain (Chain.gfp b)

/-- `gfp` is indeed a fixpoint -/
theorem gfp_fp : b (gfp b) = gfp b := by
  apply le_antisymm
  · exact pfp_gfp
  · exact gfp_pfp

/-- and indeed the largest (post)-fixpoint -/
theorem leq_gfp {x : X} (h : x ≤ b x) : x ≤ gfp b := by
  apply gfp_prop
  apply tower (inf_closed_leq (OrderHom.const X x))
  intro y hy
  calc x ≤ b x := h
    _ ≤ b y := b.mono hy

/-- relativised tower induction -/
theorem ptower {Q P : X → Prop} (hQ : Monotone Q) (hinf : inf_closed P)
    (hb : ∀ x : Chain b, Q x → P x → P (b x)) : ∀ x : Chain b, Q x → P x := by
  apply tower (P := fun x => Q x → P x) (inf_closed_impl hQ hinf)
  intro x IH hQbx
  have hQx : Q x := hQ (b_chain x) hQbx
  exact hb x hQx (IH hQx)

/-- compatible functions -/
def compat (b f : mon X) : Prop := f ° b ≤ b ° f

theorem compat_chain (x : Chain b) (f : mon X) (hf : compat b f) : f x ≤ x := by
  revert x
  apply tower (P := fun x => f x ≤ x) (inf_closed_leq f)
  intro x fx
  calc f (b x) ≤ b (f x) := hf x
    _ ≤ b x := b.mono fx

/-- an instance of `gfp_chain` which is useful in some concrete use cases -/
theorem gfp_bchain (x : Chain b) : gfp b ≤ b x := by
  exact gfp_chain x.next

/-- `gfp` coincides with Mathlib's greatest fixpoint -/
theorem gfp_eq : gfp b = OrderHom.gfp b := by
  apply le_antisymm
  · exact OrderHom.le_gfp _ gfp_pfp
  · apply leq_gfp
    exact (OrderHom.isFixedPt_gfp b).ge

end s

attribute [irreducible] gfp

/-- chain elements in a lattice of (dependent) functions, e.g. relations, can be applied -/
instance {α : Type*} {β : α → Type*} [∀ a, CompleteLattice (β a)] {b : mon (∀ a, β a)} :
    CoeFun (Chain b) (fun _ => ∀ a, β a) := ⟨Chain.elem⟩

/-- if `f ≤ g` then `gfp f ≤ gfp g` -/
@[gcongr] theorem gfp_leq {X : Type*} [CompleteLattice X] {f g : mon X} (fg : f ≤ g) :
    gfp f ≤ gfp g := by
  apply leq_gfp
  calc gfp f ≤ f (gfp f) := gfp_pfp
    _ ≤ g (gfp f) := fg _

/-- if `f ≤ g` then the final chain of `f` is covered by the final chain of `g` -/
theorem C_leq {X : Type*} [CompleteLattice X] {f g : mon X} (fg : f ≤ g) :
    ∀ x, C f x → ∃ y, C g y ∧ x ≤ y := by
  intro x hx
  induction hx with
  | @b x _ ih =>
    obtain ⟨y, Cgy, xy⟩ := ih
    refine ⟨g y, C.b Cgy, ?_⟩
    calc f x ≤ f y := f.mono xy
      _ ≤ g y := fg y
  | inf F _ ih =>
    refine ⟨sInf {y | C g y ∧ ∃ x ∈ F, x ≤ y}, ?_, ?_⟩
    · apply C.inf
      intro y hy
      exact hy.1
    · apply le_sInf
      rintro y ⟨_, x, Fx, xy⟩
      calc sInf F ≤ x := sInf_le Fx
        _ ≤ y := xy

/-- if `f = g` then the final chain of `f` is equivalent to that of `g`
(trivial here, since `==` is Leibniz equality) -/
theorem C_weq {X : Type*} [CompleteLattice X] {f g : mon X} (fg : f = g) :
    ∀ x, C f x → ∃ y, C g y ∧ x = y := by
  subst fg
  intro x hx
  exact ⟨x, hx, rfl⟩

/-! ### Symmetry arguments -/

section symmetry
variable {X : Type*} [CompleteLattice X]

/-- when the function `b` is derived from a function `s` and an involution `i`,
we get symmetry arguments -/
class Symmetrical (i : outParam (mon X)) (b : mon X) (s : outParam (mon X)) : Prop where
  symmetrical : b = s ⊓ (i ° s ° i)

/-- obvious instance (default) -/
instance symmetrical_from_def {i s : mon X} : Symmetrical i (s ⊓ (i ° s ° i)) s := ⟨rfl⟩

variable {i b s : mon X}

theorem symmetrical_apply [H : Symmetrical i b s] (x : X) : b x = s x ⊓ i (s (i x)) := by
  rw [H.symmetrical]
  rfl

variable [Involution i] [Symmetrical i b s]
include s

/-- `i` is compatible -/
theorem invol_compat : i ° b ≤ b ° i := by
  intro x
  simp only [comp_apply, symmetrical_apply, invol_cap, invol']
  rw [inf_comm]

/-- thus fixes all elements in the chain -/
theorem invol_chain (x : Chain b) : i x = x := by
  rw [← invol_fixed]
  exact compat_chain x i invol_compat

/-- whence a simpler definition of `b` on the chain -/
theorem symmetrical_chain {x : Chain b} : b x = s x ⊓ i (s x) := by
  rw [symmetrical_apply, invol_chain (i := i) x]

/-- reasoning by symmetry on plain post-fixpoints -/
theorem symmetric_pfp {x : X} (ix : i x ≤ x) (sx : x ≤ s x) : x ≤ b x := by
  rw [symmetrical_apply]
  refine le_inf sx ?_
  rw [← switch]
  have xix : x ≤ i x := (switch x x).1 ix
  calc i x ≤ x := ix
    _ ≤ s x := sx
    _ ≤ s (i x) := s.mono xix

end symmetry

end Coinduction

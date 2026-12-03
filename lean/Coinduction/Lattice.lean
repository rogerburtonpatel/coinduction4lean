/-
Port of `theories/lattice.v`: basic theory of complete lattices.

We use Mathlib's `CompleteLattice` directly. There are a few specifics to note
w.r.t. this.

- Since Mathlib lattices are partial orders, lattice equality is simply Lean
  equality. For `Prop` and function spaces equality is `↔`/pointwise thanks to
  `propext`/`funext`.
- the instances for `Prop`, dependent functions and the dual lattice are
  Mathlib's (`Prop.instCompleteLattice`, `Pi.instCompleteLattice`, `OrderDual`);
- `mon X` (monotone endofunctions) is `X →o X`, with Mathlib's pointwise
  complete lattice; composition `f ° g` is `OrderHom.comp f g`, `id` is
  `OrderHom.id`, `const` is `OrderHom.const`.
- `Proper` instances (monotonicity of the operations) are Mathlib's `gcongr`
  lemmas.
-/
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Hom.Order

namespace Coinduction

/-- composition of monotone endofunctions -/
scoped infixl:70 " ° " => OrderHom.comp

section s
variable {X : Type*} [CompleteLattice X]

/-- indexed, guarded supremum (Rocq: `sup' P f`) -/
def sup' {I : Sort*} (P : I → Prop) (f : I → X) : X := ⨆ (i) (_ : P i), f i
/-- indexed, guarded infimum (Rocq: `inf' P f`) -/
def inf' {I : Sort*} (P : I → Prop) (f : I → X) : X := ⨅ (i) (_ : P i), f i

theorem weq_spec (x y : X) : x = y ↔ x ≤ y ∧ y ≤ x := by
  constructor
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨hxy, hyx⟩
    exact le_antisymm hxy hyx

theorem sup_spec {I : Sort*} (P : I → Prop) (f : I → X) (z : X) :
    sup' P f ≤ z ↔ ∀ i, P i → f i ≤ z := by
  simp [sup', iSup_le_iff]

theorem inf_spec {I : Sort*} (P : I → Prop) (f : I → X) (z : X) :
    z ≤ inf' P f ↔ ∀ i, P i → z ≤ f i := by
  simp [inf', le_iInf_iff]

theorem cup_spec (x y z : X) : x ⊔ y ≤ z ↔ x ≤ z ∧ y ≤ z := sup_le_iff
theorem cap_spec (x y z : X) : z ≤ x ⊓ y ↔ z ≤ x ∧ z ≤ y := le_inf_iff
theorem leq_bx (x : X) : ⊥ ≤ x := bot_le
theorem leq_xt (x : X) : x ≤ ⊤ := le_top

/-- `sup` and `inf` of a predicate -/
theorem sSup_eq_sup' (P : Set X) : sSup P = sup' (· ∈ P) id := by
  simp [sup', sSup_eq_iSup]
theorem sInf_eq_inf' (P : Set X) : sInf P = inf' (· ∈ P) id := by
  simp [inf', sInf_eq_iInf]

/-! ### General properties -/

theorem antisym {x y : X} : x ≤ y → y ≤ x → x = y := le_antisymm

theorem antisym' {x y : X} (h : x ≤ y) (h' : x ≤ y → y ≤ x) : x = y := by
  apply le_antisymm h
  exact h' h

theorem from_above {x y : X} (h : ∀ z, x ≤ z ↔ y ≤ z) : x = y := by
  apply le_antisymm
  · exact (h y).2 le_rfl
  · exact (h x).1 le_rfl

theorem from_below {x y : X} (h : ∀ z, z ≤ x ↔ z ≤ y) : x = y := by
  apply le_antisymm
  · exact (h x).1 le_rfl
  · exact (h y).2 le_rfl

/-! ### Least upper bounds -/

@[gcongr] theorem sup_leq {I : Sort*} {P P' : I → Prop} {f f' : I → X}
    (hP : ∀ i, P i → P' i) (hf : ∀ i, f i ≤ f' i) : sup' P f ≤ sup' P' f' := by
  rw [sup_spec]
  intro i hi
  calc f i ≤ f' i := hf i
    _ ≤ sup' P' f' := (sup_spec _ _ _).1 le_rfl i (hP i hi)

theorem leq_xsup' {I : Sort*} (P : I → Prop) (f : I → X) (i : I) (h : P i) :
    f i ≤ sup' P f :=
  (sup_spec P f _).1 le_rfl i h

theorem leq_xsup (P : Set X) (x : X) (h : x ∈ P) : x ≤ sSup P := le_sSup h

theorem eleq_xsup {I : Sort*} (P : I → Prop) (f : I → X) (i : I) (x : X) (h : P i)
    (hx : x ≤ f i) : x ≤ sup' P f := by
  calc x ≤ f i := hx
    _ ≤ sup' P f := leq_xsup' P f i h

theorem sup_bot {I : Sort*} (f : I → X) : sup' (fun _ => False) f = ⊥ := by
  apply le_antisymm _ bot_le
  rw [sup_spec]
  intro i h
  exact h.elim

theorem sup_single {I : Sort*} (f : I → X) (i : I) : sup' (Eq i) f = f i := by
  apply le_antisymm
  · rw [sup_spec]
    rintro j rfl
    exact le_rfl
  · exact leq_xsup' _ _ i rfl

theorem sup_top : sSup (⊤ : Set X) = ⊤ := by
  apply le_antisymm le_top
  apply le_sSup
  exact Set.mem_univ _

/-! ### Binary join -/

theorem leq_xcup (x y z : X) (h : z ≤ x ∨ z ≤ y) : z ≤ x ⊔ y := by
  rcases h with h | h
  · exact le_sup_of_le_left h
  · exact le_sup_of_le_right h

theorem cup_l (x y : X) : x ≤ x ⊔ y := le_sup_left
theorem cup_r (x y : X) : y ≤ x ⊔ y := le_sup_right
theorem cupA (x y z : X) : x ⊔ (y ⊔ z) = x ⊔ y ⊔ z := (sup_assoc x y z).symm
theorem cupC (x y : X) : x ⊔ y = y ⊔ x := sup_comm x y
theorem cupI (x : X) : x ⊔ x = x := sup_idem x
theorem cupbx (x : X) : ⊥ ⊔ x = x := bot_sup_eq x
theorem cupxb (x : X) : x ⊔ ⊥ = x := sup_bot_eq x
theorem cuptx (x : X) : ⊤ ⊔ x = ⊤ := top_sup_eq x
theorem cupxt (x : X) : x ⊔ ⊤ = ⊤ := sup_top_eq x

theorem sup_cup {I : Sort*} (f : I → X) (P Q : I → Prop) :
    sup' (fun i => P i ∨ Q i) f = sup' P f ⊔ sup' Q f := by
  apply le_antisymm
  · rw [sup_spec]
    rintro i (h | h)
    · exact le_sup_of_le_left (leq_xsup' _ _ i h)
    · exact le_sup_of_le_right (leq_xsup' _ _ i h)
  · apply sup_le
    · apply sup_leq
      · intro i h
        exact Or.inl h
      · intro i
        exact le_rfl
    · apply sup_leq
      · intro i h
        exact Or.inr h
      · intro i
        exact le_rfl

/-! ### Greatest lower bounds (Rocq: obtained by duality) -/

@[gcongr] theorem inf_leq {I : Sort*} {P P' : I → Prop} {f f' : I → X}
    (hP : ∀ i, P' i → P i) (hf : ∀ i, f i ≤ f' i) : inf' P f ≤ inf' P' f' :=
  sup_leq (X := Xᵒᵈ) hP hf

theorem leq_infx' {I : Sort*} (P : I → Prop) (f : I → X) (i : I) (h : P i) :
    inf' P f ≤ f i :=
  leq_xsup' (X := Xᵒᵈ) P f i h

theorem leq_infx (P : Set X) (x : X) (h : x ∈ P) : sInf P ≤ x :=
  leq_xsup (X := Xᵒᵈ) P x h

theorem eleq_infx {I : Sort*} (P : I → Prop) (f : I → X) (i : I) (x : X) (h : P i)
    (hx : f i ≤ x) : inf' P f ≤ x :=
  eleq_xsup (X := Xᵒᵈ) P f i x h hx

theorem inf_bot {I : Sort*} (f : I → X) : inf' (fun _ => False) f = ⊤ :=
  sup_bot (X := Xᵒᵈ) f

theorem inf_single {I : Sort*} (f : I → X) (i : I) : inf' (Eq i) f = f i :=
  sup_single (X := Xᵒᵈ) f i

theorem inf_cup {I : Sort*} (f : I → X) (P Q : I → Prop) :
    inf' (fun i => P i ∨ Q i) f = inf' P f ⊓ inf' Q f :=
  sup_cup (X := Xᵒᵈ) f P Q

theorem inf_top : sInf (⊤ : Set X) = ⊥ :=
  sup_top (X := Xᵒᵈ)

/-! ### Binary meet -/

theorem leq_capx (x y z : X) (h : x ≤ z ∨ y ≤ z) : x ⊓ y ≤ z :=
  leq_xcup (X := Xᵒᵈ) x y z h

theorem cap_l (x y : X) : x ⊓ y ≤ x := inf_le_left
theorem cap_r (x y : X) : x ⊓ y ≤ y := inf_le_right
theorem capA (x y z : X) : x ⊓ (y ⊓ z) = x ⊓ y ⊓ z := (inf_assoc x y z).symm
theorem capC (x y : X) : x ⊓ y = y ⊓ x := inf_comm x y
theorem capI (x : X) : x ⊓ x = x := inf_idem x
theorem captx (x : X) : ⊤ ⊓ x = x := top_inf_eq x
theorem capxt (x : X) : x ⊓ ⊤ = x := inf_top_eq x
theorem capbx (x : X) : ⊥ ⊓ x = ⊥ := bot_inf_eq x
theorem capxb (x : X) : x ⊓ ⊥ = ⊥ := inf_bot_eq x

end s

/-! ### The complete lattice of monotone endofunctions -/

section mon
variable {X : Type*} [CompleteLattice X]

/-- monotone endofunctions -/
abbrev mon (X : Type*) [CompleteLattice X] := X →o X

@[simp] theorem sup'_apply {I : Sort*} (P : I → Prop) (f : I → mon X) (x : X) :
    sup' P f x = sup' P (fun i => f i x) := by
  simp [sup', OrderHom.iSup_apply]
@[simp] theorem inf'_apply {I : Sort*} (P : I → Prop) (f : I → mon X) (x : X) :
    inf' P f x = inf' P (fun i => f i x) := by
  simp [inf', OrderHom.iInf_apply]

@[simp] theorem comp_apply (f g : mon X) (x : X) : (f ° g) x = f (g x) := rfl

@[gcongr] theorem comp_leq {f f' g g' : mon X} (hf : f ≤ f') (hg : g ≤ g') :
    f ° g ≤ f' ° g' := by
  intro x
  calc f (g x) ≤ f (g' x) := f.mono (hg x)
    _ ≤ f' (g' x) := hf _

theorem compA (f g h : mon X) : f ° (g ° h) = f ° g ° h := rfl
theorem compIx (f : mon X) : OrderHom.id ° f = f := rfl
theorem compxI (f : mon X) : f ° OrderHom.id = f := rfl

/-! monotone functions applied to infs/sups -/
theorem mon_sup {I : Sort*} (g : I → X) (f : mon X) (P : I → Prop) :
    sup' P (fun i => f (g i)) ≤ f (sup' P g) := by
  rw [sup_spec]
  intro i h
  apply f.mono
  exact leq_xsup' P g i h

theorem mon_cup (f : mon X) (x y : X) : f x ⊔ f y ≤ f (x ⊔ y) := by
  apply sup_le
  · exact f.mono le_sup_left
  · exact f.mono le_sup_right

theorem mon_inf {I : Sort*} (g : I → X) (f : mon X) (P : I → Prop) :
    f (inf' P g) ≤ inf' P (fun i => f (g i)) := by
  rw [inf_spec]
  intro i h
  apply f.mono
  exact leq_infx' P g i h

theorem mon_cap (f : mon X) (x y : X) : f (x ⊓ y) ≤ f x ⊓ f y := by
  apply le_inf
  · exact f.mono inf_le_left
  · exact f.mono inf_le_right

/-! operations on `mon X` behave as expected on the left of compositions -/
theorem msup_o {I : Sort*} (f : I → mon X) (P : I → Prop) (h : mon X) :
    sup' P f ° h = sup' P (fun i => f i ° h) := by
  ext
  simp
theorem mcup_o (f g h : mon X) : (f ⊔ g) ° h = f ° h ⊔ g ° h := rfl
theorem mbot_o (f : mon X) : (⊥ : mon X) ° f = ⊥ := rfl
theorem minf_o {I : Sort*} (f : I → mon X) (P : I → Prop) (h : mon X) :
    inf' P f ° h = inf' P (fun i => f i ° h) := by
  ext
  simp
theorem mcap_o (f g h : mon X) : (f ⊓ g) ° h = f ° h ⊓ g ° h := rfl
theorem mtop_o (f : mon X) : (⊤ : mon X) ° f = ⊤ := rfl

/-! only one inclusion holds in general when they are on the right -/
theorem o_msup {I : Sort*} (f : I → mon X) (P : I → Prop) (h : mon X) :
    sup' P (fun i => h ° f i) ≤ h ° sup' P f := by
  intro x
  simp only [sup'_apply, comp_apply]
  rw [sup_spec]
  intro i hi
  apply h.mono
  exact leq_xsup' _ (fun i => f i x) i hi

theorem o_mcup (h f g : mon X) : h ° f ⊔ h ° g ≤ h ° (f ⊔ g) := by
  intro x
  exact mon_cup h (f x) (g x)

theorem o_minf {I : Sort*} (f : I → mon X) (P : I → Prop) (h : mon X) :
    h ° inf' P f ≤ inf' P (fun i => h ° f i) := by
  intro x
  simp only [inf'_apply, comp_apply]
  rw [inf_spec]
  intro i hi
  apply h.mono
  exact leq_infx' _ (fun i => f i x) i hi

theorem o_mcap (h f g : mon X) : h ° (f ⊓ g) ≤ h ° f ⊓ h ° g := by
  intro x
  exact mon_cap h (f x) (g x)

/-- application is monotone in both arguments -/
@[gcongr] theorem app_leq {f g : mon X} {x y : X} (hfg : f ≤ g) (hxy : x ≤ y) :
    f x ≤ g y := by
  calc f x ≤ f y := f.mono hxy
    _ ≤ g y := hfg y

end mon

/-! ### Involutions -/

section involutions
variable {X : Type*} [CompleteLattice X]

/-- `i` is an involution: `i ° i = id` -/
class Involution (i : mon X) : Prop where
  invol : i ° i = OrderHom.id

variable {i : mon X} [I : Involution i]

theorem invol' (x : X) : i (i x) = x := by
  have h := I.invol
  exact congrArg (· x) h

theorem switch (x y : X) : i x ≤ y ↔ x ≤ i y := by
  constructor
  · intro h
    have h := i.mono h
    rwa [invol'] at h
  · intro h
    have h := i.mono h
    rwa [invol'] at h

theorem Switch (f g : mon X) : i ° f ≤ g ↔ f ≤ i ° g := by
  constructor
  · intro h x
    rw [comp_apply, ← switch]
    exact h x
  · intro h x
    rw [comp_apply, switch]
    exact h x

theorem invol_fixed (x : X) : i x ≤ x ↔ i x = x := by
  constructor
  · intro h
    apply le_antisymm h
    rw [← switch]
    exact h
  · intro h
    exact h.le

theorem invol_bot : i ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  rw [switch]
  exact bot_le

theorem invol_cup (x y : X) : i (x ⊔ y) = i x ⊔ i y := by
  apply le_antisymm _ (mon_cup i x y)
  rw [switch]
  calc x ⊔ y = i (i x) ⊔ i (i y) := by rw [invol', invol']
    _ ≤ i (i x ⊔ i y) := mon_cup i _ _

theorem invol_sup {A : Sort*} (f : A → X) (P : A → Prop) :
    i (sup' P f) = sup' P (fun a => i (f a)) := by
  apply le_antisymm _ (mon_sup f i P)
  rw [switch]
  calc sup' P f = sup' P (fun a => i (i (f a))) := by simp only [invol']
    _ ≤ i (sup' P fun a => i (f a)) := mon_sup _ i P

theorem invol_top : i ⊤ = ⊤ := by
  apply le_antisymm le_top
  rw [← switch]
  exact le_top

theorem invol_cap (x y : X) : i (x ⊓ y) = i x ⊓ i y := by
  apply le_antisymm (mon_cap i x y)
  rw [← switch]
  calc i (i x ⊓ i y) ≤ i (i x) ⊓ i (i y) := mon_cap i _ _
    _ = x ⊓ y := by rw [invol', invol']

theorem invol_inf {A : Sort*} (f : A → X) (P : A → Prop) :
    i (inf' P f) = inf' P (fun a => i (f a)) := by
  apply le_antisymm (mon_inf f i P)
  rw [← switch]
  calc i (inf' P fun a => i (f a)) ≤ inf' P (fun a => i (i (f a))) := mon_inf _ i P
    _ = inf' P f := by simp only [invol']

end involutions

end Coinduction

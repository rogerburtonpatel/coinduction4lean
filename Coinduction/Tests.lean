/-
Tests for the tactics of `Coinduction.Tactics`.

As in Mathlib's tactic tests, goals that are not the point of a test are closed with
`test_sorry`, and goal shapes are checked with `guard_target`/`guard_hyp`: syntactically
(`=ₛ`, `:ₛ`) when possible, and up to reducible unfolding (`=`, `:`) when they mention a chain
element `↑R`, whose coercion elaborates differently when written by hand.
-/
import Coinduction.Tactics

open Coinduction

set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace Coinduction.Tests

private axiom test_sorry : ∀ {α}, α

section s
/-! on binary relations on natural numbers -/
variable (b c s : mon (ℕ → ℕ → Prop))

example : gfp b 5 6 := by
  coinduction R H
  guard_hyp H : R 5 6
  guard_target = b R 5 6
  exact test_sorry

example : gfp b 5 6 := by
  coinduction R _
  exact test_sorry

example : gfp b 5 6 ∧ gfp b 7 8 := by
  coinduction R H
  guard_hyp H : R 5 6 ∧ R 7 8
  exact test_sorry

example : gfp b 5 6 ∧ gfp b 7 8 := by
  coinduction R ⟨H, H'⟩
  guard_hyp H' : R 7 8
  guard_target = b R 5 6 ∧ b R 7 8
  exact test_sorry

example : ∀ n, gfp b (n + n) (n + n) := by
  coinduction R H
  guard_hyp H : ∀ n, R (n + n) (n + n)
  exact test_sorry

example : ∀ n m (_ : n = m), gfp b (n + n) (m + m) := by
  coinduction R H
  exact test_sorry

example : ∀ n m (_ : n = m), gfp b (n + n) (m + m) ∧ ∀ k, gfp b (n + k) (k + m) := by
  coinduction R H
  guard_target = ∀ n m (_ : n = m), b R (n + n) (m + m) ∧ ∀ k, b R (n + k) (k + m)
  exact test_sorry

example : gfp b 5 6 ∧ gfp c 7 8 := by
  fail_if_success coinduction R H     -- duly failing: several gfps
  exact test_sorry

example : gfp b 5 6 := by
  coinduction R H
  suffices R 4 5 from test_sorry
  accumulate H'
  guard_hyp H' : R 4 5
  guard_target = b R 4 5
  suffices R 3 2 from test_sorry
  accumulate H''
  suffices (∀ x, R x 1) ∧ R 0 18 from test_sorry
  accumulate ⟨H''', H''''⟩
  guard_hyp H : R 5 6
  guard_hyp H''' : ∀ x, R x 1
  guard_target = (∀ x, b R x 1) ∧ b R 0 18
  exact test_sorry

/- a symmetric function -/
abbrev bs (s : mon (ℕ → ℕ → Prop)) := s ⊓ (converse ° s ° converse)

example : ∀ n m, gfp (bs s) n m := by
  coinduction R H
  symmetric
  guard_target = ∀ n m, s R n m
  exact test_sorry

example : ∀ n m, gfp (bs s) (n + m) (m + n) := by
  coinduction R H
  symmetric
  exact test_sorry

example : ∀ n m, gfp (bs s) (n + m) (m + m) := by
  fail_if_success symmetric
  coinduction R H
  fail_if_success symmetric
  symmetric using skip
  guard_target =ₛ ∀ R : ℕ → ℕ → Prop, (∀ n m, R (n + m) (m + m)) → ∀ n m, R (m + m) (n + m)
  fail_if_success (clear * -; aesop (config := { terminal := true }))
  all_goals exact test_sorry

example : ∀ n m, (∀ a, gfp (bs s) (n + a) (a + m)) ∧ (∀ b, gfp (bs s) (b + m) (n + b)) := by
  coinduction R H
  symmetric
  exact test_sorry

end s

/-! `symmetric` states the symmetry requirement in a user-friendly way:
with the user's bound names, and a plain relation type -/
section sym_names
variable (s : mon (ℕ → ℕ → Prop))

example : ∀ n m, gfp (bs s) (n + m) (m + n) := by
  coinduction R H
  symmetric using
    intro R' h
    guard_hyp R' :ₛ ℕ → ℕ → Prop
    intro n m
    exact h m n
  exact test_sorry
end sym_names

/-! support for heterogeneous relations of arbitrary arity -/
section h
variable (b : mon (ℕ → Bool → ℕ ⊕ Bool → Unit → Prop))

example : gfp b 4 true (.inl 5) () := by
  coinduction R H
  suffices ∀ c, R 3 c (.inr c) () from test_sorry
  accumulate H'
  suffices ∀ n, R n false (.inl n) () from test_sorry
  accumulate H''
  guard_target = ∀ n, b R n false (.inl n) ()
  exact test_sorry
end h

/-! even dependent arities -/
section h
variable (T : ℕ → Type) (f : ∀ n, T n) (b : mon (∀ n, T n → T (n + n) → Prop))

example : gfp b _ (f 2) (f 4) := by
  coinduction R H
  suffices ∀ n x, R n (f n) x from test_sorry
  accumulate H'
  exact test_sorry
end h

/-! step/unstep -/
section u
variable {X : Type} (b : mon (X → Prop))

example : ∀ x, gfp b x → gfp b x := by
  intro x H
  step
  guard_target =ₛ b (gfp b) x
  unstep
  guard_target =ₛ gfp b x
  step at H
  guard_hyp H :ₛ b (gfp b) x
  unstep in H
  guard_hyp H :ₛ gfp b x
  exact H

example : ∀ (R : Chain b) x, R x → R x := by
  intro R x _
  step
  guard_target = b R x
  -- note: we cannot unstep, we cannot step in the hypothesis
  fail_if_success unstep            -- duly failing
  exact test_sorry

/- `step` goes through quantifiers, implications and conjunctions,
like `coinduction`, while hypotheses are left untouched -/
example : ∀ x, gfp b x → gfp b x ∧ ∀ y, x = y → gfp b y := by
  step
  guard_target =ₛ ∀ x, gfp b x → b (gfp b) x ∧ ∀ y, x = y → b (gfp b) y
  exact test_sorry

example : ∀ (R : Chain b) x, R x → R x ∧ R x := by
  intro R
  step
  guard_target = ∀ x, R x → b R x ∧ b R x
  exact test_sorry

/- a named gfp -/
def gfpb := gfp b

example : ∀ x, gfpb b x := by
  step
  guard_target =ₛ ∀ x, b (gfp b) x
  exact test_sorry

example : True := by
  fail_if_success step              -- no gfp
  trivial

end u

/-! `step` with two distinct relations in the conclusions -/
section u
variable {X : Type} (b c : mon (X → Prop))

example : ∀ x, gfp b x ∧ gfp c x := by
  fail_if_success step              -- two gfps
  exact test_sorry

example : ∀ (R : Chain b) x, R x ∧ gfp b x := by
  intro R
  fail_if_success step              -- a chain element and a gfp
  exact test_sorry

/-! failures of `step` (and of `coinduction`) can be caught -/
example (R : X → Prop) : ∀ x, b R x := by
  intro x
  try step                          -- no gfp
  try (coinduction S H)
  first | step | skip
  guard_target =ₛ b R x
  exact test_sorry

example : ∀ x, gfp b x ∧ x = x := by
  try step                          -- `x = x` is not a gfp
  guard_target =ₛ ∀ x, gfp b x ∧ x = x
  exact test_sorry

example : ∀ x, gfp b x ∧ gfp c x := by
  first | step | skip               -- two gfps
  guard_target =ₛ ∀ x, gfp b x ∧ gfp c x
  exact test_sorry

/- `step` keeps a hypothesis shadowed by `specialize` at its specialized type -/
example (HP : ∀ n : ℕ, n = n) (Hb : ∀ x, b (gfp b) x) : ∀ x, gfp b x := by
  specialize HP 0
  step
  fail_if_success have := HP 1
  exact Hb

end u

/-! gfp in hypotheses -/
section u
variable {X : Type} (b c : mon (X → Prop))

example : ∀ x, gfp b x → gfp b x := by
  coinduction P H                   -- note how the gfp is kept in the hypothesis
  guard_hyp H : ∀ x, gfp b x → P x
  exact test_sorry

example : ∀ x, gfp b x → gfp c x := by
  coinduction P H
  guard_target = ∀ x, gfp b x → c P x
  exact test_sorry
end u

/-! named gfps -/
section m
variable {X : Type} (b c : mon (X → Prop))

example : ∀ x, gfpb b x := by
  coinduction P H
  exact test_sorry

example : ∀ x, gfp b x ∧ gfpb b x := by
  coinduction P H
  exact test_sorry

example : ∀ x, gfpb b x ∧ gfp c x := by
  intro
  fail_if_success coinduction P H   -- duly failing: two gfps
  exact test_sorry

example : ∀ x, gfpb b x ∧ True := by
  intro
  fail_if_success coinduction P H   -- duly failing: True is not a gfp
  exact test_sorry
end m

/-! parametric named gfps -/
section s
variable (W : Type → Type) (b : ∀ X, mon (W X → W X → Prop))
def bisimW (X : Type) := gfp (b X)
variable (X : Type)

example : ∀ t u, bisimW W b X t u := by
  coinduction r cih
  exact test_sorry
end s

/-! dependent+parametric+named -/
section s
variable (T : ℕ → Type) (f : ∀ n, T n) (b : ∀ X, mon (∀ n, List X → T n → T (n + n) → Prop))
def bisimD (X : Type) := gfp (b X)
variable (X : Type)

example : ∀ n l t u, bisimD T b X n l t u := by
  coinduction r cih
  exact test_sorry
end s

/-! indexed: the function itself depends on a value
(use case in itrees: flags enable/disable rules so that strong, weak and expansions are defined
at once) -/
section i
variable (T : Type) (b : Bool → mon (T → T → Prop))
def bisimI (flag : Bool) := gfp (b flag)
def sbisim := bisimI T b false
def wbisim := bisimI T b true

example : ∀ t u, bisimI T b true t u := by
  coinduction r cih
  exact test_sorry

example : ∀ t u, wbisim T b t u := by
  coinduction r cih
  exact test_sorry

example : ∀ flag t u, bisimI T b flag t u := by
  fail_if_success coinduction r cih -- duly failing: flag should be fixed and introduced first
  intro flag
  coinduction r cih
  exact test_sorry
end i

/-! naming relations (in Lean, the names must be reducible for instances to be found) -/
section n
variable (T : Type)
abbrev prop := Prop
abbrev pred (B : Type) := B → prop
abbrev rel (A B : Type) := A → pred B
variable (b : mon (rel T T))

example : ∀ t u, gfp b t u := by
  coinduction r cih
  exact test_sorry
end n

/-! bad arities -/
section n
variable [CompleteLattice Type] (b : mon (ℕ → Type))

noncomputable example : ∀ n : ℕ, gfp b n := by
  fail_if_success coinduction r cih
  exact test_sorry
end n

/-! hypotheses shadowing a variable (e.g., after `specialize`) are kept in the new goals -/
section shadow
variable (b : mon (ℕ → Prop)) (s : mon (ℕ → ℕ → Prop))

example (HP : ∀ n : ℕ, n = n) : ∀ n, gfp b n := by
  specialize HP 0
  coinduction R H
  fail_if_success have := HP 1
  exact test_sorry

example (HP : ∀ n : ℕ, n = n) (Hb : ∀ (R : Chain b) n, b R n) : ∀ R : Chain b, R 0 := by
  intro R
  specialize HP 0
  accumulate H
  fail_if_success have := HP 1
  exact Hb R 0

example (HP : ∀ n : ℕ, n = n) : ∀ n m, gfp (bs s) n m := by
  specialize HP 0
  coinduction R H
  symmetric
  fail_if_success have := HP 1
  exact test_sorry
end shadow

/-! `tower induction` -/
section tower_induction
variable (b : mon (ℕ → ℕ → Prop))

/- the chain must be in the context -/
example : ∀ (c : Chain b), c 4 5 → c 5 6 := by
  fail_if_success tower induction
  intro c
  tower induction
  guard_target = (c 4 5 → c 5 6) → b c 4 5 → b c 5 6
  intro CIH Hb
  guard_target = b c 5 6
  exact test_sorry

/- quantifiers, conjunctions, implications, premises with or without the chain;
names are preserved -/
example : ∀ (c : Chain b), ∀ n m, n = m → (c n m → c m n) ∧ ∀ k, c k k := by
  intro c
  tower induction
  guard_target = (∀ n m, n = m → (c n m → c m n) ∧ ∀ k, c k k) →
    ∀ n' m', n' = m' → (b c n' m' → b c m' n') ∧ ∀ k', b c k' k'
  exact test_sorry

/- gfps in premises are left untouched -/
example : ∀ (c : Chain b) n m, gfp b n m → c m n := by
  intro c
  tower induction
  guard_target = (∀ n m, gfp b n m → c m n) → ∀ n' m', gfp b n' m' → b c m' n'
  exact test_sorry

/- definitions such as `Proper`, `respectful` and `flip` are unfolded -/
example (Q : ℕ → ℕ → Prop) :
    ∀ (c : Chain b), Proper (respectful Q (respectful Q (flip (· → ·)))) (c : ℕ → ℕ → Prop) := by
  intro c
  tower induction
  intro IH x y Hxy x' y' Hxy' H
  guard_target = b c x x'
  exact test_sorry

/- `↔` is supported as well -/
example (Q : ℕ → ℕ → Prop) :
    ∀ (c : Chain b), Proper (respectful Q (respectful Q Iff)) (c : ℕ → ℕ → Prop) := by
  intro c
  tower induction
  intro IH x y Hxy x' y' Hxy'
  constructor <;> intro H
  · guard_target = b c y y'
    exact test_sorry
  · guard_target = b c x x'
    exact test_sorry

/- several chains -/
example : ∀ (c d : Chain b), c 4 5 := by
  intro c d
  fail_if_success tower induction
  tower induction with c
  guard_target = c 4 5 → b c 4 5
  exact test_sorry

/- failures, which can be caught -/
example : ∀ (c : Chain b), c 4 5 → 4 = 5 := by
  intro c
  fail_if_success tower induction   -- conclusion not about the chain
  try tower induction
  exact test_sorry

example : ∀ (c : Chain b), b c 4 5 := by
  intro c
  fail_if_success tower induction   -- conclusion not about the chain itself
  exact test_sorry

example : ∀ (c : Chain b), (∀ n, c n n → c n (n + 1)) → c 4 5 := by
  intro c
  tower induction                   -- premises may contain any formula
  exact test_sorry

example : ∀ (c : Chain b), (b c 4 5 → c 4 5) := by
  intro c
  fail_if_success tower induction   -- premise not about the chain itself
  exact test_sorry

/- the old chain is kept when hypotheses mention it -/
example : ∀ (c : Chain b), c 1 2 → c 4 5 := by
  intro c H
  tower induction
  guard_target = ∀ c' : Chain b, c' 4 5 → b c' 4 5
  exact test_sorry

/- the obtained goal is enough to conclude -/
example (Hb : ∀ (c : Chain b) n, (c n n → c n (n + 1)) → b c n n → b c n (n + 1)) :
    ∀ (c : Chain b) n, c n n → c n (n + 1) := by
  intro c
  tower induction
  intro IH n
  exact Hb c n (IH n)

end tower_induction

/-! `tower induction` at a dependent arity, with premises sharing binders with the conclusion
(up-to bind) -/
section tower_induction_bind
variable {T : Type → Type} {X Y X' Y' : Type} (RR : X → Y → Prop) (RR' : X' → Y' → Prop)
variable (b : mon (∀ (X Y : Type) (_ : X → Y → Prop) (_ : T X) (_ : T Y), Prop))
variable (bind : ∀ {A B : Type} (_ : T A) (_ : A → T B), T B)

example (c : Chain b) : ∀ (x : T X) (y : T Y) (k1 : X → T X') (k2 : Y → T Y'),
    c X Y RR x y →
    (∀ x' y', RR x' y' → c X' Y' RR' (k1 x') (k2 y')) →
    c X' Y' RR' (bind x k1) (bind y k2) := by
  tower induction
  intro IH x y k1 k2 Hxy Hk
  guard_hyp Hxy : b c X Y RR x y
  guard_hyp Hk : ∀ x' y', RR x' y' → b c X' Y' RR' (k1 x') (k2 y')
  exact test_sorry

example (c : Chain b) : ∀ (x : T X) (y : T Y) (k1 : X → T X') (k2 : Y → T Y'),
    gfp b X Y RR x y →
    (∀ x' y', RR x' y' → c X' Y' RR' (k1 x') (k2 y')) →
    c X' Y' RR' (bind x k1) (bind y k2) := by
  tower induction
  intro IH x y k1 k2 Hxy Hk
  guard_hyp Hxy :ₛ gfp b X Y RR x y
  exact test_sorry

end tower_induction_bind

end Coinduction.Tests

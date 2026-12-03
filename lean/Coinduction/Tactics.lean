/-
Tactics for coinductive (n-ary, possibly dependent) relations.

- `coinduction R H` starts a proof by (enhanced) coinduction: on a goal `∀ x y…,
  gfp b u v ∧ ∀ z, P → gfp b s t`, it moves to `R : Chain b`, `H : ∀ x y…, ↑R u
  v ∧ ∀ z, P → ↑R s t` `⊢ ∀ x y…, b ↑R u v ∧ ∀ z, P → b ↑R s t`. `H` may be an
  `rintro` pattern. The gfp may be hidden behind a definition (e.g. `bisim :=
  gfp b`).
- `accumulate H` (or `accumulate H with R`) accumulates the current goal `∀ i j,
  ↑R p q` into the candidate: it is added as hypothesis `H`, and the goal
  becomes `∀ i j, b ↑R p q`.
- `step` turns `R` into `b R` in the conclusions of the goal, where `R` is `gfp
  b` or `↑c` for a chain element `c`; `unstep` turns `b (gfp b)` back into `gfp
  b`; `step at h` / `unstep at h` do the same in hypothesis `h`.
- `tower induction` (or `tower induction with c`) performs tower induction on
  the chain element `c`; premises of the goal may mention `c`.
- `symmetric` (or `symmetric with R`, `symmetric using tac`) reasons by symmetry
  when `b` is defined from a function `s` and `converse` (see `Symmetrical`),
  playing only half of the game. The symmetry requirement on the goal is
  discharged by `tac` (default: `aesop`).

Each tactic works more or less like this:

1. The goal is traversed in `MetaM`, and the relation is abstracted,
2. the inf-closedness (or monotonicity) proof is built compositionally from the
   combinators below, which is universe polymorphic and supports arbitrary
   (dependent) arities.
-/
import Coinduction.Rel
import Mathlib.Tactic.ClearExcept
import Aesop

namespace Coinduction.Tactics

/-! ### Inf-closed formulas -/

section ic
variable {X : Type*} [CompleteLattice X]

/-- the identity predicate on `Prop` is inf-closed -/
theorem inf_closed_prop : inf_closed fun p : Prop => p := by
  intro T hT
  simpa [sInf_Prop_eq] using hT

/-- evaluating a function at a point preserves inf-closedness -/
theorem inf_closed_app {α : Type*} {β : α → Type*} [∀ a, CompleteLattice (β a)] (a : α)
    {P : β a → Prop} (hP : inf_closed P) : inf_closed fun R : (∀ a, β a) => P (R a) := by
  intro T hT
  rw [sInf_apply, ← sInf_image' (s := T) (f := fun R => R a)]
  apply hP
  rintro _ ⟨R, hR, rfl⟩
  exact hT R hR

/-- equivalences between monotone inf-closed predicates are inf-closed -/
theorem inf_closed_iff {P Q : X → Prop} (hP : Monotone P) (hP' : inf_closed P)
    (hQ : Monotone Q) (hQ' : inf_closed Q) : inf_closed fun x => (P x ↔ Q x) := by
  intro T hT
  have hPQ : P (sInf T) → Q (sInf T) := by
    apply inf_closed_impl hP hQ' T
    intro x hx
    exact (hT x hx).1
  have hQP : Q (sInf T) → P (sInf T) := by
    apply inf_closed_impl hQ hP' T
    intro x hx
    exact (hT x hx).2
  exact ⟨hPQ, hQP⟩

/-- constant true predicates are inf-closed -/
theorem inf_closed_true : inf_closed fun _ : X => True := by
  intro T hT
  trivial

/-! ### Monotone formulas -/

theorem monotone_prop : Monotone fun p : Prop => p := by
  intro p q h
  exact h

theorem monotone_app {α : Type*} {β : α → Type*} [∀ a, CompleteLattice (β a)] (a : α)
    {P : β a → Prop} (hP : Monotone P) : Monotone fun R : (∀ a, β a) => P (R a) := by
  intro R S h
  exact hP (h a)

theorem monotone_all {A : Sort*} {P : A → X → Prop} (hP : ∀ a, Monotone (P a)) :
    Monotone fun x => ∀ a, P a x := by
  intro x y h H a
  exact hP a h (H a)

theorem monotone_and {P Q : X → Prop} (hP : Monotone P) (hQ : Monotone Q) :
    Monotone fun x => P x ∧ Q x := by
  intro x y h H
  exact ⟨hP h H.1, hQ h H.2⟩

theorem monotone_true : Monotone fun _ : X => True := by
  intro x y h H
  trivial

end ic

/-! ### Proof principles applied by the tactics -/

section principles
variable {X : Type*} [CompleteLattice X] {b : mon X}

/-- tower induction, for the tactic `coinduction` -/
theorem tower {P : X → Prop} (hP : inf_closed P) (h : ∀ R : Chain b, P R → P (b R)) :
    P (gfp b) := by
  apply gfp_prop
  exact Coinduction.tower hP h

/-- tower induction on an arbitrary chain element, for the tactic `tower induction`
(here `P` may have premises mentioning the candidate) -/
theorem itower {P : X → Prop} (hP : inf_closed P) (h : ∀ R : Chain b, P R → P (b R))
    (R : Chain b) : P R :=
  Coinduction.tower hP h R

/-- relativised tower induction, for the tactic `accumulate`:
`Q` collects the existing assumptions about the candidate, and the goal `P` is accumulated -/
theorem ptower {Q P : X → Prop} (hQ : Monotone Q) (hP : inf_closed P)
    (h : ∀ R : Chain b, Q R → P R → P (b R)) (R : Chain b) : Q R → P R :=
  Coinduction.ptower hQ hP h R

/-- for the tactic `step`, where `R` is either `gfp b` or an element of the chain of `b` -/
theorem step {R : X} (hR : b R ≤ R) {P : X → Prop} (hP : Monotone P) : P (b R) → P R := by
  intro h
  exact hP hR h

/-- transporting a monotone formula along an inequality, for `step at`, `unstep` -/
theorem transfer {R S : X} (h : R ≤ S) {P : X → Prop} (hP : Monotone P) : P R → P S := by
  intro H
  exact hP h H

end principles

/-- symmetry principle, for the tactic `symmetric`: when the goal `P` is preserved by
`converse`, it suffices to play half of the game -/
theorem by_symmetry {A : Type*} {b s : mon (A → A → Prop)} [Symmetrical converse b s]
    {P : (A → A → Prop) → Prop} (hP : inf_closed P) (R : Chain b)
    (C : ∀ S, P S → P (converse S)) (h : P (s R)) : P (b R) := by
  rw [symmetrical_chain (i := converse) (x := R), ← sInf_pair]
  apply hP
  rintro _ (rfl | rfl)
  · exact h
  · exact C _ h

open Lean Meta Elab Tactic

/-! ### Relation types and atoms -/

/-- normalise a relation type `∀ x₁ … xₙ, Prop`, unfolding definitions along the way -/
partial def normRelType (T : Expr) : MetaM Expr := do
  let T ← whnf T
  match T with
  | .forallE n A B bi =>
    withLocalDecl n bi A fun x => do mkForallFVars #[x] (← normRelType (B.instantiate1 x))
  | _ =>
    unless T.isProp do
      throwError "unrecognised arity: expected a type of the form `∀ x₁ … xₙ, Prop`, got{indentExpr T}"
    return T

/-- number of arguments of a normalised relation type -/
def arityOf : Expr → Nat
  | .forallE _ _ B _ => arityOf B + 1
  | _ => 0

/-- proof of `inf_closed (fun R => R a₁ … aₙ)` (or `Monotone`, when `mono`),
for `T` the (normalised) type of `R` -/
partial def atomProof (mono : Bool) (T : Expr) (args : List Expr) : MetaM Expr := do
  match args with
  | [] =>
    return mkConst (if mono then ``monotone_prop else ``inf_closed_prop)
  | a :: as =>
    let .forallE n A B bi := T | throwError "arity mismatch"
    let h ← atomProof mono (B.instantiate1 a) as
    let instTy ← withLocalDecl n bi A fun x => do
      mkForallFVars #[x] (← mkAppM ``CompleteLattice #[B.instantiate1 x])
    let inst ← synthInstance instTy
    mkAppOptM (if mono then ``monotone_app else ``inf_closed_app)
      #[A, Expr.lam n A B bi, inst, a, none, h]

/-- context for parsing formulas -/
structure PCtx where
  /-- the tactic name, for error messages -/
  what : String
  /-- the relation to abstract -/
  rel : Expr
  /-- its normalised type -/
  relTy : Expr
  /-- its arity -/
  arity : Nat
  /-- for `tower induction`: premises mentioning this chain element are formulas -/
  chain? : Option FVarId := none

/-- is `e` the relation `c.rel` applied to `c.arity` arguments? -/
def atomArgs? (c : PCtx) (e : Expr) : MetaM (Option (Array Expr)) := do
  let n := e.getAppNumArgs
  if n < c.arity then return none
  let args := e.getAppArgs
  let pre := mkAppN e.getAppFn (args.extract 0 (n - c.arity))
  if ← isDefEq pre c.rel then return some (args.extract (n - c.arity) n) else return none

/-- `parse c R mono e` abstracts the relation `c.rel` in the conclusions of the formula `e`
(of the shape `∀ x, A ∧ (P → B) …`), replacing it by the free variable `R`.
It returns the abstracted body and a proof that `fun R => body` is inf-closed
(or monotone, when `mono`). -/
partial def parse (c : PCtx) (R : Expr) (mono : Bool) (e : Expr) : MetaM (Expr × Expr) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``And 2 then
    let (bp, hp) ← parse c R mono (e.getArg! 0)
    let (bq, hq) ← parse c R mono (e.getArg! 1)
    return (mkApp2 (mkConst ``And) bp bq,
      ← mkAppM (if mono then ``monotone_and else ``inf_closed_cap) #[hp, hq])
  if let .forallE n A B bi := e then
    if let some cv := c.chain? then
      -- (in monotone mode, i.e., within a premise, such binders are kept as they are)
      if A.containsFVar cv && !mono then
        if B.hasLooseBVars then
          throwError "{c.what}: dependent premise mentioning the candidate:{indentExpr A}"
        let (bp, mp) ← parse c R true A
        let (bq, hq) ← parse c R false B
        return (.forallE n bp bq bi, ← mkAppM ``inf_closed_impl #[mp, hq])
    return ← withLocalDecl n bi A fun x => do
      let (bx, hx) ← parse c R mono (B.instantiate1 x)
      return (← mkForallFVars #[x] bx,
        ← mkAppM (if mono then ``monotone_all else ``inf_closed_all)
          #[← mkLambdaFVars #[x] hx])
  if c.chain?.isSome && !mono && e.isAppOfArity ``Iff 2 then
    let p := e.getArg! 0
    let q := e.getArg! 1
    let (bp, mp) ← parse c R true p
    let (_, hp) ← parse c R false p
    let (bq, mq) ← parse c R true q
    let (_, hq) ← parse c R false q
    return (mkApp2 (mkConst ``Iff) bp bq, ← mkAppM ``inf_closed_iff #[mp, hp, mq, hq])
  if let some args ← atomArgs? c e then
    return (mkAppN R args, ← atomProof mono c.relTy args.toList)
  -- otherwise unfold the head of `e` (e.g. `Proper`, `respectful`, `flip`) and retry
  let e' ← whnfCore e
  if e' != e then return ← parse c R mono e'
  if let some e' ← unfoldDefinition? e then return ← parse c R mono e'
  throwError "{c.what}: unrecognised subterm:{indentExpr e}"

/-- abstracts the relation of `c` in `e`, returning `fun R => body` and the proof -/
def abstractRel (c : PCtx) (X : Expr) (mono : Bool) (e : Expr) : MetaM (Expr × Expr) :=
  withLocalDeclD `R X fun R => do
    let (body, h) ← parse c R mono e
    if h.containsFVar R.fvarId! then throwError "{c.what}: internal error (proof mentions R)"
    return (← mkLambdaFVars #[R] body, h)

def mkPCtx (what : String) (rel X : Expr) (chain? : Option FVarId := none) : MetaM PCtx := do
  let relTy ← normRelType X
  return { what, rel, relTy, arity := arityOf relTy, chain? }

/-! ### Finding the relation -/

/-- `gfp b` or `↑c` at the head of `e`, possibly after unfolding definitions -/
partial def headRel? (allowChain : Bool) (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfCore e
  if e.isAppOf ``Coinduction.gfp && e.getAppNumArgs ≥ 3 then
    return some (mkAppN e.getAppFn (e.getAppArgs.extract 0 3))
  if allowChain && e.isAppOf ``Chain.elem && e.getAppNumArgs ≥ 4 then
    return some (mkAppN e.getAppFn (e.getAppArgs.extract 0 4))
  match ← unfoldDefinition? e with
  | some e => headRel? allowChain e
  | none => return none

/-- the relation at the head of the first conclusion of `e` -/
partial def findRel (allowChain : Bool) (what : String) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``And 2 then return ← findRel allowChain what (e.getArg! 0)
  if let .forallE n A B bi := e then
    return ← withLocalDecl n bi A fun x => do
      let r ← findRel allowChain what (B.instantiate1 x)
      if r.containsFVar x.fvarId! then
        throwError "{what}: the relation{indentExpr r}\ndepends on the quantified variable \
          `{x}`; introduce it first"
      return r
  match ← headRel? allowChain e with
  | some r => return r
  | none =>
    throwError "{what}: did not recognise a gfp{if allowChain then " or an element of a chain"
      else ""}:{indentExpr e}"

/-- some occurrence of `gfp b` in `e` -/
def findGfp (what : String) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e.find? fun e => e.isAppOf ``Coinduction.gfp && e.getAppNumArgs ≥ 3 &&
      !(mkAppN e.getAppFn (e.getAppArgs.extract 0 3)).hasLooseBVars with
  | some e => return mkAppN e.getAppFn (e.getAppArgs.extract 0 3)
  | none => throwError "{what}: no gfp found in{indentExpr e}"

/-- `(X, inst, b)` when `ty` is `Chain b` -/
def chainType? (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOfArity ``Chain 3 then return some (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2)
  return none

/-- the chain element in the context: the unique one when `unique`, the last one otherwise -/
def findChain (what : String) (unique : Bool) : TacticM FVarId := withMainContext do
  let mut cs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← chainType? d.type).isSome then cs := cs.push d
  if cs.isEmpty then throwError "{what}: could not find the coinductive candidate (no chain in \
    the context)"
  if unique && cs.size > 1 then
    throwError "{what}: several chains in the context ({mkFVar cs[0]!.fvarId} and \
      {mkFVar cs[1]!.fvarId}), use `{what} with c`"
  return cs.back!.fvarId

def mkElem (X inst b c : Expr) : MetaM Expr := mkAppOptM ``Chain.elem #[X, inst, b, c]
def mkAppB (b e : Expr) : MetaM Expr := mkAppM ``DFunLike.coe #[b, e]

/-- `∀ c : Chain b, P ↑c → P (b ↑c)` -/
def towerGoal (X inst b P : Expr) (n : Name) : MetaM Expr := do
  withLocalDeclD n (← mkAppOptM ``Chain #[X, inst, b]) fun c => do
    let e ← mkElem X inst b c
    mkForallFVars #[c] (← mkArrow (P.beta #[e]) (P.beta #[← mkAppB b e]))

def assignChecked (what : String) (g : MVarId) (pf : Expr) : MetaM Unit := do
  unless ← isDefEq (← inferType pf) (← g.getType) do
    throwError "{what}: could not match the goal"
  g.assign pf

/-! ### Core implementations -/

def coinductionCore (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let rel ← findRel false "coinduction" ty
  let #[X, inst, b] := rel.getAppArgs | throwError "coinduction: unexpected gfp"
  let c ← mkPCtx "coinduction" rel X
  let (P, hic) ← abstractRel c X false ty
  let m ← mkFreshExprSyntheticOpaqueMVar (← towerGoal X inst b P `R) (← g.getTag)
  assignChecked "coinduction" g (← mkAppOptM ``tower #[X, inst, b, P, hic, m])
  return m.mvarId!

def stepCore (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let rel ← findRel true "step" ty
  let args := rel.getAppArgs
  let (X, inst, b) := (args[0]!, args[1]!, args[2]!)
  let hR ← if rel.isAppOf ``Coinduction.gfp then mkAppOptM ``pfp_gfp #[X, inst, b]
    else mkAppOptM ``b_chain #[X, inst, b, args[3]!]
  let c ← mkPCtx "step" rel X
  let (P, hm) ← abstractRel c X true ty
  let m ← mkFreshExprSyntheticOpaqueMVar (P.beta #[← mkAppB b rel]) (← g.getTag)
  assignChecked "step" g (← mkAppOptM ``step #[X, inst, b, rel, hR, P, hm, m])
  return m.mvarId!

/-- transport a formula `T` along `gfp b ≤ b (gfp b)` (when `forward`) or
`b (gfp b) ≤ gfp b`, returning the new formula and the transport function -/
def transferGfp (what : String) (forward : Bool) (T : Expr) : MetaM (Expr × Expr) := do
  let g ← findGfp what T
  let #[X, inst, b] := g.getAppArgs | throwError "{what}: unexpected gfp"
  let bg ← mkAppB b g
  let (src, tgt, h) ← if forward then
      pure (g, bg, ← mkAppOptM ``gfp_pfp #[X, inst, b])
    else pure (bg, g, ← mkAppOptM ``pfp_gfp #[X, inst, b])
  let c ← mkPCtx what src X
  let (P, hm) ← abstractRel c X true T
  return (P.beta #[tgt], ← mkAppOptM ``transfer #[X, inst, src, tgt, h, P, hm])

/-- `unstep`: replaces `b (gfp b)` by `gfp b` in the conclusions of the goal -/
def unstepCore (g : MVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- goal `P (b (gfp b))`, new goal `P (gfp b)`, transported forward
  let gf ← findGfp "unstep" ty
  let #[X, inst, b] := gf.getAppArgs | throwError "unstep: unexpected gfp"
  let c ← mkPCtx "unstep" (← mkAppB b gf) X
  let (P, hm) ← abstractRel c X true ty
  let m ← mkFreshExprSyntheticOpaqueMVar (P.beta #[gf]) (← g.getTag)
  let h ← mkAppOptM ``gfp_pfp #[X, inst, b]
  assignChecked "unstep" g
    (← mkAppOptM ``transfer #[X, inst, gf, ← mkAppB b gf, h, P, hm, m])
  return m.mvarId!

/-- `step at h` (`forward`) and `unstep at h` -/
def stepAtCore (what : String) (forward : Bool) (g : MVarId) (h : FVarId) : MetaM MVarId :=
  g.withContext do
    let T ← instantiateMVars (← h.getType)
    let (T', f) ← transferGfp what forward T
    return (← g.replace h (mkApp f (mkFVar h)) T').mvarId

def towerInductionCore (g : MVarId) (cv : FVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let cDecl ← cv.getDecl
  let some (X, inst, b) ← chainType? cDecl.type
    | throwError "tower induction: {mkFVar cv} is not an element of a chain"
  let c := mkFVar cv
  let pc ← mkPCtx "tower induction" (← mkElem X inst b c) X (some cv)
  let (P, hic) ← abstractRel pc X false ty
  let m ← mkFreshExprSyntheticOpaqueMVar (← towerGoal X inst b P cDecl.userName) (← g.getTag)
  assignChecked "tower induction" g
    (← mkAppOptM ``itower #[X, inst, b, P, hic, m, c])
  -- replace the old chain element by the new one, when possible
  try
    let m' ← m.mvarId!.clear cv
    return (← m'.intro cDecl.userName).2
  catch _ => return m.mvarId!

/-- returns the new goal, and the number of hypotheses to re-introduce after the chain -/
def accumulateCore (g : MVarId) (cv : FVarId) : MetaM (MVarId × Nat) := do
  -- revert the hypotheses mentioning the candidate
  let deps ← g.withContext do
    let mut deps : Array FVarId := #[]
    let mut seen : Array FVarId := #[cv]
    let start := (← cv.getDecl).index
    for d in ← getLCtx do
      if d.index ≤ start || d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if seen.any (ty.containsFVar ·) then
        deps := deps.push d.fvarId
        seen := seen.push d.fvarId
    return deps
  let (_, g) ← g.revert deps (preserveOrder := true)
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (X, inst, b) ← chainType? (← cv.getType)
      | throwError "accumulate: {mkFVar cv} is not an element of a chain"
    let c := mkFVar cv
    -- split the reverted hypotheses from the conclusion
    let mut hyps : Array (Name × Expr) := #[]
    let mut concl := ty
    for _ in [0:deps.size] do
      let .forallE n A B _ := concl | throwError "accumulate: internal error"
      if B.hasLooseBVars then throwError "accumulate: dependent hypotheses about the candidate"
      hyps := hyps.push (n, A)
      concl := B
    let pc ← mkPCtx "accumulate" (← mkElem X inst b c) X
    withLocalDeclD `R X fun R => do
      let mut bodies := #[]
      let mut monos := #[]
      for (_, A) in hyps do
        let (bA, mA) ← parse pc R true A
        bodies := bodies.push bA
        monos := monos.push mA
      let (bG, hG) ← parse pc R false concl
      if bodies.any (·.containsFVar cv) || bG.containsFVar cv then
        throwError "accumulate: the candidate {c} occurs in an unsupported position"
      -- `Q R := A₁ ∧ … ∧ Aₙ ∧ True`
      let Qbody := bodies.foldr (mkApp2 (mkConst ``And)) (mkConst ``True)
      let hQ ← monos.foldrM (fun m acc => mkAppM ``monotone_and #[m, acc])
        (← mkAppOptM ``monotone_true #[X, inst])
      let Q ← mkLambdaFVars #[R] Qbody
      let P ← mkLambdaFVars #[R] bG
      -- the new goal `∀ c', A₁[c'] → … → Aₙ[c'] → G[c'] → G[b c']`
      let chainTy ← mkAppOptM ``Chain #[X, inst, b]
      let cName := (← cv.getDecl).userName
      let newTy ← withLocalDeclD cName chainTy fun c' => do
        let e ← mkElem X inst b c'
        let inner ← mkArrow (P.beta #[e]) (P.beta #[← mkAppB b e])
        let body := (hyps.zip bodies).foldr (init := inner) fun ((n, _), bA) acc =>
          .forallE n (bA.replaceFVar R e) acc .default
        mkForallFVars #[c'] body
      let m ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
      -- `h : ∀ c', Q ↑c' → P ↑c' → P (b ↑c')`
      let h ← withLocalDeclD cName chainTy fun c' => do
        let e ← mkElem X inst b c'
        withLocalDeclD `q (Q.beta #[e]) fun q => withLocalDeclD `p (P.beta #[e]) fun p => do
          let mut projs := #[]
          let mut cur := q
          for _ in [0:hyps.size] do
            projs := projs.push (← mkAppM ``And.left #[cur])
            cur ← mkAppM ``And.right #[cur]
          mkLambdaFVars #[c', q, p] (mkAppN m (#[c'] ++ projs ++ #[p]))
      let core ← mkAppOptM ``ptower #[X, inst, b, Q, P, hQ, hG, h, c]
      let pf ← withLocalDecls (hyps.map fun (n, A) => (n, .default, fun _ => pure A)) fun hs => do
        let conj ← hs.foldrM (fun h acc => mkAppM ``And.intro #[h, acc]) (mkConst ``True.intro)
        mkLambdaFVars hs (mkApp core conj)
      check pf
      assignChecked "accumulate" g pf
      let m' ← m.mvarId!.clear cv
      let (_, m'') ← m'.introNP (deps.size + 1)
      return (m'', deps.size)

/-- returns the symmetry requirement and the new goal -/
def symmetricCore (g : MVarId) (cv : FVarId) : MetaM (MVarId × MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (X, inst, b) ← chainType? (← cv.getType)
    | throwError "symmetric: {mkFVar cv} is not an element of a chain"
  let c := mkFVar cv
  let relTy ← normRelType X
  unless arityOf relTy == 2 do throwError "symmetric: not a binary relation"
  let A := relTy.bindingDomain!
  let monX ← inferType b
  let symTy ← mkAppOptM ``Symmetrical
    #[X, inst, ← mkFreshExprMVar monX, b, ← mkFreshExprMVar monX]
  let _ ← try synthInstance symTy catch _ =>
    throwError "symmetric: the gfp is not defined through a symmetric function \
      (no instance of{indentExpr symTy})"
  let symTy ← instantiateMVars symTy
  let s := symTy.getArg! 4
  let pc ← mkPCtx "symmetric" (← mkAppB b (← mkElem X inst b c)) X
  let (P, hic, reqTy) ← withLocalDeclD `R X fun R => do
    let (body, h) ← parse pc R false ty
    let swapped := body.replace fun e =>
      if e.getAppFn == R && e.getAppNumArgs == 2 then some (mkApp2 R (e.getArg! 1) (e.getArg! 0))
      else none
    return (← mkLambdaFVars #[R] body, h, ← mkForallFVars #[R] (← mkArrow body swapped))
  let mreq ← mkFreshExprSyntheticOpaqueMVar reqTy
  let mmain ← mkFreshExprSyntheticOpaqueMVar (P.beta #[← mkAppB s (← mkElem X inst b c)])
    (← g.getTag)
  assignChecked "symmetric" g
    (← mkAppOptM ``by_symmetry #[A, b, s, none, P, hic, c, mreq, mmain])
  return (mreq.mvarId!, mmain.mvarId!)

/-! ### Tactics -/

/-- `coinduction R H` starts a proof by (enhanced) coinduction, on a goal of the shape
`∀ x y…, gfp b u v ∧ ∀ z, P → gfp b s t`. -/
syntax (name := coinductionTac) &"coinduction " ident ppSpace rintroPat : tactic

elab_rules : tactic
  | `(tactic| coinduction $R $H) => do
    liftMetaTactic fun g => return [← coinductionCore g]
    evalTactic (← `(tactic| intro $R:ident; rintro $H:rintroPat))

/-- `accumulate H` adds the current goal `∀ i j, ↑R p q` to the coinduction hypotheses about
the candidate `R`, and moves to `∀ i j, b ↑R p q`. -/
syntax (name := accumulateTac) &"accumulate " rintroPat (" with " ident)? : tactic

elab_rules : tactic
  | `(tactic| accumulate $H $[with $c?]?) => do
    let cv ← match c? with
      | some c => getFVarId c
      | none => findChain "accumulate" false
    let g ← getMainGoal
    let (g', _) ← accumulateCore g cv
    replaceMainGoal [g']
    evalTactic (← `(tactic| rintro $H:rintroPat))

/-- `step` replaces `R` by `b R` in the conclusions of the goal, where `R` is `gfp b` or a chain
element; `step at h` replaces `gfp b` by `b (gfp b)` in `h`. -/
syntax (name := stepTac) &"step" : tactic
@[inherit_doc stepTac] syntax (name := stepAtTac) &"step" " at " ident : tactic
@[inherit_doc stepTac] syntax (name := stepInTac) &"step" " in " ident : tactic

elab_rules : tactic
  | `(tactic| step) => liftMetaTactic fun g => return [← stepCore g]

macro_rules | `(tactic| step in $h) => `(tactic| step at $h)

elab_rules : tactic
  | `(tactic| step at $h) => do
    let h ← getFVarId h
    liftMetaTactic fun g => return [← stepAtCore "step" true g h]

/-- `unstep` replaces `b (gfp b)` by `gfp b` in the conclusions of the goal;
`unstep at h` replaces `b (gfp b)` by `gfp b` in `h`. -/
syntax (name := unstepTac) &"unstep" : tactic
@[inherit_doc unstepTac] syntax (name := unstepAtTac) &"unstep" " at " ident : tactic
@[inherit_doc unstepTac] syntax (name := unstepInTac) &"unstep" " in " ident : tactic

elab_rules : tactic
  | `(tactic| unstep) => liftMetaTactic fun g => return [← unstepCore g]

macro_rules | `(tactic| unstep in $h) => `(tactic| unstep at $h)

elab_rules : tactic
  | `(tactic| unstep at $h) => do
    let h ← getFVarId h
    liftMetaTactic fun g => return [← stepAtCore "unstep" false g h]

/-- `tower induction` performs tower induction on the (unique) chain element `c` in the context:
on a goal `∀ x y…, ↑c u v → (∀ z, P → ↑c s t) → ↑c p q`, it moves to
`(∀ x y…, ↑c u v → … → ↑c p q) → ∀ x y…, b ↑c u v → (∀ z, P → b ↑c s t) → b ↑c p q`. -/
syntax (name := towerInductionTac) &"tower " &"induction" (" with " ident)? : tactic

elab_rules : tactic
  | `(tactic| tower induction $[with $c?]?) => do
    let cv ← match c? with
      | some c => getFVarId c
      | none => findChain "tower induction" true
    liftMetaTactic fun g => return [← towerInductionCore g cv]

/-- `symmetric` reasons by symmetry: on a goal `∀ x y…, b ↑R u v` where `b` is symmetrical
(`Symmetrical converse b s`), it moves to `∀ x y…, s ↑R u v`, after proving that the goal is
symmetric with the given tactic (default: `aesop`). -/
syntax (name := symmetricTac) &"symmetric" (" with " ident)? (" using " tacticSeq)? : tactic

elab_rules : tactic
  | `(tactic| symmetric $[with $c?]? $[using $tac?]?) => do
    let cv ← match c? with
      | some c => getFVarId c
      | none => findChain "symmetric" false
    let g :: gs ← getGoals | throwError "symmetric: no goals"
    let (req, main) ← symmetricCore g cv
    setGoals [req]
    match tac? with
    | some tac => evalTactic tac
    | none =>
      try evalTactic (← `(tactic| (clear * -; aesop (config := { terminal := true }))))
      catch _ => throwError "symmetric: could not get symmetry automatically"
    setGoals ((← getGoals) ++ main :: gs)

end Coinduction.Tactics

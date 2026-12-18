module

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

Each tactic works the same way:

1. the relation is abstracted from the goal, `P := fun R => goal[R/rel]`, while a
   proof that `P` is inf-closed (or monotone) is built compositionally from the
   combinators below (universe polymorphic, supporting arbitrary dependent arities);
2. the corresponding proof principle is applied with `refine`, letting the elaborator
   infer everything else.
-/
public import Coinduction.Rel
public import Mathlib.Tactic.ClearExcept
public import Aesop
public meta import Lean.Elab.Tactic.ElabTerm


@[expose] public section

namespace Coinduction.Tactics

/-! ### Inf-closed and monotone formulas -/

section combinators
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
  constructor
  · exact inf_closed_impl hP hQ' T fun x hx => (hT x hx).1
  · exact inf_closed_impl hQ hP' T fun x hx => (hT x hx).2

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

end combinators

/-! ### Proof principles -/

/-- coinduction, by tower induction on the chain element `gfp b` -/
theorem gfp_tower {X : Type*} [CompleteLattice X] {b : mon X} {P : X → Prop}
    (hP : inf_closed P) (h : ∀ R : Chain b, P R → P (b R)) : P (gfp b) :=
  gfp_prop (tower hP h)

/-- symmetry: when the goal `P` is preserved by `converse`, it suffices to play half of the
game -/
theorem by_symmetry {A : Type*} {b s : mon (A → A → Prop)} [Symmetrical converse b s]
    {P : (A → A → Prop) → Prop} (hP : inf_closed P) (R : Chain b)
    (C : ∀ S, P S → P (converse S)) (h : P (s R)) : P (b R) := by
  rw [symmetrical_chain (i := converse) (x := R), ← sInf_pair]
  apply hP
  rintro _ (rfl | rfl)
  · exact h
  · exact C _ h

open Lean Meta Elab Tactic

/-! ### Abstracting the relation -/

/-- proof that `fun R => R a₁ … aₙ` is inf-closed (or monotone, when `mono`), where `f` is
`R a₁ … aₖ` and `args` are the remaining arguments -/
meta partial def atomProof (mono : Bool) (f : Expr) : List Expr → MetaM Expr
  | [] => return mkConst (if mono then ``monotone_prop else ``inf_closed_prop)
  | a :: args => do
    let .forallE n A B bi ← whnf (← inferType f) | throwError "not a relation: {f}"
    mkAppOptM (if mono then ``monotone_app else ``inf_closed_app)
      #[A, Expr.lam n A B bi, none, a, none, ← atomProof mono (mkApp f a) args]

/-- `abstract rel R arity chain? mono e` replaces `rel` by the variable `R` in the conclusions
of `e` (through conjunctions, quantifiers and implications, unfolding definitions as needed),
returning the new body and a proof that `fun R => body` is inf-closed (monotone, when `mono`).
With `chain? = some c`, premises mentioning `c` are abstracted as well, monotonically. -/
meta partial def abstract (rel R : Expr) (arity : Nat) (chain? : Option FVarId) (mono : Bool)
    (e : Expr) : MetaM (Expr × Expr) := do
  let go := abstract rel R arity chain?
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    let (p, hp) ← go mono e.appFn!.appArg!
    let (q, hq) ← go mono e.appArg!
    return (mkAnd p q, ← mkAppM (if mono then ``monotone_and else ``inf_closed_cap) #[hp, hq])
  if e.isConstOf ``True && mono then
    return (e, ← mkAppOptM ``monotone_const #[← inferType R, none, none, none, e])
  if let .forallE n A B bi := e then
    if let some c := chain? then
      if !mono && !B.hasLooseBVars && A.containsFVar c then
        let (p, hp) ← go true A
        let (q, hq) ← go false B
        return (.forallE n p q bi, ← mkAppM ``inf_closed_impl #[hp, hq])
    return ← withLocalDecl n bi A fun x => do
      let (q, hq) ← go mono (B.instantiate1 x)
      return (← mkForallFVars #[x] q,
        ← mkAppM (if mono then ``monotone_all else ``inf_closed_all) #[← mkLambdaFVars #[x] hq])
  if chain?.isSome && !mono && e.isAppOfArity ``Iff 2 then
    let (p, mp) ← go true e.appFn!.appArg!
    let (q, mq) ← go true e.appArg!
    let (_, hp) ← go false e.appFn!.appArg!
    let (_, hq) ← go false e.appArg!
    return (mkIff p q, ← mkAppM ``inf_closed_iff #[mp, hp, mq, hq])
  let k := e.getAppNumArgs
  if k ≥ arity then
    let args := e.getAppArgs.extract (k - arity) k
    if ← isDefEq (e.getBoundedAppFn arity) rel then
      return (mkAppN R args, ← atomProof mono R args.toList)
  let e' ← whnfCore e
  if e' != e then return ← go mono e'
  let some e' ← unfoldDefinition? e | throwError "unrecognised subterm:{indentExpr e}"
  go mono e'

/-- a proof that `fun R => e[R/rel]` is inf-closed (or monotone, when `mono`), with that very
type, `R` being abstracted in the conclusions of `e` (see `abstract`) -/
meta def abstractRel (rel : Expr) (mono : Bool) (e : Expr) (chain? : Option FVarId := none) :
    TermElabM Term := do
  let X ← inferType rel
  let arity ← forallTelescopeReducing X fun xs _ => pure xs.size
  let (P, h) ← withLocalDeclD `R X fun R => do
    let (body, h) ← abstract rel R arity chain? mono (← instantiateMVars e)
    return (← mkLambdaFVars #[R] body, h)
  let ty ← mkAppM (if mono then ``Monotone else ``inf_closed) #[P]
  Term.exprToSyntax (← mkExpectedTypeHint h ty)

/-! ### Finding the relation -/

/-- the relation heading the first conclusion of `e`: `gfp b`, or `↑c` when `chain` -/
meta partial def findRel (chain : Bool) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .forallE n A B bi := e then
    return ← withLocalDecl n bi A fun x => do
      let r ← findRel chain (B.instantiate1 x)
      if r.containsFVar x.fvarId! then
        throwError "the relation{indentExpr r}\ndepends on `{x}`, introduce it first"
      return r
  if e.isAppOfArity ``And 2 then return ← findRel chain e.appFn!.appArg!
  if e.isAppOf ``gfp && e.getAppNumArgs ≥ 3 then
    return e.getBoundedAppFn (e.getAppNumArgs - 3)
  if chain && e.isAppOf ``Chain.elem && e.getAppNumArgs ≥ 4 then
    return e.getBoundedAppFn (e.getAppNumArgs - 4)
  let e' ← whnfCore e
  if e' != e then return ← findRel chain e'
  let some e' ← unfoldDefinition? e
    | throwError "no gfp{if chain then " or chain element" else ""} found in{indentExpr e}"
  findRel chain e'

/-- some closed occurrence of `gfp b` in `e` -/
meta def findGfp (e : Expr) : MetaM Expr := do
  let isGfp (e : Expr) := e.isAppOf ``gfp && e.getAppNumArgs ≥ 3
  let some e := e.find? fun e => isGfp e && !(e.getBoundedAppFn (e.getAppNumArgs - 3)).hasLooseBVars
    | throwError "no gfp found in{indentExpr e}"
  return e.getBoundedAppFn (e.getAppNumArgs - 3)

/-- the given chain element, or the last (unique, when `unique`) one in the context -/
meta def getChain (unique : Bool) : Option Ident → TacticM FVarId
  | some c => getFVarId c
  | none => withMainContext do
    let cs ← (← getLCtx).getFVarIds.filterM fun x => do
      let d ← x.getDecl
      return !d.isImplementationDetail && (← whnfR (← instantiateMVars d.type)).isAppOf ``Chain
    let some c := cs.back? | throwError "no chain in the context"
    if unique && cs.size > 1 then throwError "several chains in the context, use `with`"
    return c

/-- `b x` -/
meta def mkAppB (b x : Expr) : MetaM Expr := mkAppM ``DFunLike.coe #[b, x]

/-! ### Tactics -/

/-- `coinduction R H` starts a proof by (enhanced) coinduction, on a goal of the shape
`∀ x y…, gfp b u v ∧ ∀ z, P → gfp b s t`. -/
elab (name := coinductionTac) &"coinduction " R:ident ppSpace H:rintroPat : tactic =>
  withMainContext do
    let goal ← getMainTarget
    let h ← abstractRel (← findRel false goal) false goal
    evalTactic (← `(tactic| (refine gfp_tower $h ?_; intro $R:ident; rintro $H:rintroPat)))

/-- `accumulate H` adds the current goal `∀ i j, ↑R p q` to the coinduction hypotheses about
the candidate `R`, and moves to `∀ i j, b ↑R p q`. -/
syntax (name := accumulateTac) &"accumulate " rintroPat (" with " ident)? : tactic

elab_rules : tactic | `(tactic| accumulate $H $[with $c]?) => do
  let c ← getChain false c
  withMainContext do
    let cDecl ← c.getDecl
    let deps := (← getLCtx).foldl (init := #[]) fun deps d =>
      if d.index > cDecl.index && !d.isImplementationDetail && d.type.containsFVar c then
        deps.push d else deps
    let rel ← mkAppM ``Chain.elem #[.fvar c]
    let hQ ← abstractRel rel true (deps.foldr (mkAnd ·.type ·) (mkConst ``True))
    let hP ← abstractRel rel false (← getMainTarget) c
    let q ← Term.exprToSyntax <| ← deps.foldrM (init := mkConst ``True.intro) fun d q =>
      mkAppM ``And.intro #[d.toExpr, q]
    evalTactic (← `(tactic| refine ptower $hQ $hP ?_ $(← Term.exprToSyntax (.fvar c)) $q))
    liftMetaTactic1 fun g => do (← g.tryClearMany (deps.map (·.fvarId))).clear c
    let pats ← deps.mapM fun d => `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent d.userName):ident)
    let pats := pats.push (← `(Lean.Parser.Tactic.rcasesPatLo| -))
    evalTactic (← `(tactic| rintro $(mkIdent cDecl.userName):ident ⟨$pats,*⟩ $H:rintroPat))

/-- `step` replaces `R` by `b R` in the conclusions of the goal, where `R` is `gfp b` or a chain
element; `unstep` replaces `b (gfp b)` by `gfp b`. With `at h` (or `in h`), they act on the
gfps in the hypothesis `h` instead. -/
syntax stepLoc := (" at " <|> " in ") ident

@[inherit_doc stepLoc] syntax (name := stepTac) &"step" (stepLoc)? : tactic
@[inherit_doc stepLoc] syntax (name := unstepTac) &"unstep" (stepLoc)? : tactic

/-- `step` (`forward`) and `unstep` -/
meta def stepCore (forward : Bool) (loc : Option (TSyntax ``stepLoc)) : TacticM Unit :=
  withMainContext do
    let h? : Option Ident := loc.map (⟨·.raw[1]⟩)
    let e ← match h? with
      | some h => instantiateMVars (← (← getFVarId h).getType)
      | none => getMainTarget
    -- `old` is replaced by `new`; `hle : new ≤ old` in the goal, `old ≤ new` in a hypothesis
    let (old, hle) ← if forward then
        let r ← findRel h?.isNone e
        let b := r.getArg! 2
        pure (r, ← match h?, r.isAppOf ``gfp with
          | some _, _ => mkAppOptM ``gfp_pfp #[none, none, b]
          | none, true => mkAppOptM ``pfp_gfp #[none, none, b]
          | none, false => mkAppOptM ``b_chain #[none, none, b, r.appArg!])
      else
        let g ← findGfp e
        let b := g.getArg! 2
        pure (← mkAppB b g, ← mkAppOptM (if h?.isSome then ``pfp_gfp else ``gfp_pfp)
          #[none, none, b])
    let hP ← abstractRel old true e
    let hle ← Term.exprToSyntax hle
    match h? with
    | some h => evalTactic (← `(tactic| replace $h:ident := Monotone.imp $hP $hle $h))
    | none => evalTactic (← `(tactic| refine Monotone.imp $hP $hle ?_))

elab_rules : tactic
  | `(tactic| step $[$loc]?) => stepCore true loc
  | `(tactic| unstep $[$loc]?) => stepCore false loc

/-- `tower induction` performs tower induction on the (unique) chain element `c` in the context:
on a goal `∀ x y…, ↑c u v → (∀ z, P → ↑c s t) → ↑c p q`, it moves to
`(∀ x y…, ↑c u v → … → ↑c p q) → ∀ x y…, b ↑c u v → (∀ z, P → b ↑c s t) → b ↑c p q`. -/
syntax (name := towerInductionTac) &"tower " &"induction" (" with " ident)? : tactic

elab_rules : tactic | `(tactic| tower induction $[with $c]?) => do
  let c ← getChain true c
  withMainContext do
    let hP ← abstractRel (← mkAppM ``Chain.elem #[.fvar c]) false (← getMainTarget) c
    evalTactic (← `(tactic| refine tower $hP ?_ $(← Term.exprToSyntax (.fvar c))))
    -- replace the old chain element by the new one, when possible
    let name ← c.getUserName
    liftMetaTactic1 fun g => do
      try return (← (← g.clear c).intro name).2 catch _ => return g

/-- `symmetric` reasons by symmetry: on a goal `∀ x y…, b ↑R u v` where `b` is symmetrical
(`Symmetrical converse b s`), it moves to `∀ x y…, s ↑R u v`, after proving that the goal is
symmetric with the given tactic (default: `aesop`). -/
syntax (name := symmetricTac) &"symmetric" (" with " ident)? (" using " tacticSeq)? : tactic

elab_rules : tactic | `(tactic| symmetric $[with $c]? $[using $tac]?) => do
  let c ← getChain false c
  let tac ← match tac with
    | some tac => pure tac
    | none => `(tacticSeq| clear * -; aesop (config := { terminal := true }))
  withMainContext do
    let .app _ b ← whnfR (← instantiateMVars (← c.getType)) | throwError "not a chain"
    let rel ← mkAppB b (← mkAppM ``Chain.elem #[.fvar c])
    let hP ← abstractRel rel false (← getMainTarget)
    let c ← Term.exprToSyntax (.fvar c)
    evalTactic (← `(tactic| refine by_symmetry $hP $c ?_ ?_))
    evalTactic (← `(tactic| focus (simp only [converse_apply]; ($tac))))

end Coinduction.Tactics

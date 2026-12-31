/-
  lib/NatLC.lean — T46 shared library, cycle 30: `lib_nat_lc` (natural-number equations as integer linear combinations of hypotheses).

  lib_nat cannot use hypotheses, and the natural-subtraction lemmas use propext, so "this natural-number equation from h₁, h₂" had to be rewritten by hand
  (BSD_LOG: "subtraction (whose core lemmas carry propext) … lib_nat for the arithmetic").
      lib_nat_lc [h₁, …, hₙ] [c₁, …, cₙ]          (hᵢ : aᵢ = bᵢ natural-number equations, cᵢ : Int, may be negative)
  lifts the goal lhs = rhs (+, ·, numerals, x ^ numeral) to the integers and checks ↑lhs − ↑rhs = Σ cᵢ (↑aᵢ − ↑bᵢ) with the normalizer.
  The integer-side reader (reifyZ) descends into Int.ofNat (natural-number expression) and reads +, ·, numerals as is (definitionally equal).
    of_int, natLC_close

  Lean 4 core only (the tactic uses `import Lean`), no axioms.
-/
import lib.IntRing
import lib.LinComb

namespace LibNatLC
open DetChain LibRing LibInt

theorem of_int {a b : Nat} (h : Int.ofNat a = Int.ofNat b) : a = b := Int.ofNat.inj h

theorem cast_eq {a b : Nat} (h : a = b) : Int.ofNat a = Int.ofNat b := congrArg Int.ofNat h

namespace Tac
open Lean Meta Elab Tactic

partial def reifyN (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let a := mkApp (mkConst ``Int.ofNat) e
    let as ← get
    let i ← match as.findIdx? (· == a) with
      | some i => pure i
      | none => do set (as.push a); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reifyN a
    let (y, ey) ← reifyN b
    return (f x y, mkApp2 (mkConst n) ex ey)
  if let some k := e.rawNatLit? then return (.const k, mkApp (mkConst ``E.const) (toExpr (Int.ofNat k)))
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr (Int.ofNat k)))
    | none => atom
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) => bin .add ``E.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) => bin .mul ``E.mul a b
  | (``Nat.succ, #[a]) => do
    let (x, ex) ← reifyN a
    return (.add x (.const 1), mkApp2 (mkConst ``E.add) ex (mkApp (mkConst ``E.const) (toExpr (1 : Int))))
  | (``HPow.hPow, #[_, _, _, _, a, n]) | (``Nat.pow, #[a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reifyN a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | _ => atom

/-- Reading integer expressions: CRing intR operations, Int's +, −, ·, sign, numerals, and Int.ofNat (natural-number expression). -/
partial def reifyZ (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reifyZ a
    let (y, ey) ← reifyZ b
    return (f x y, mkApp2 (mkConst n) ex ey)
  match ← liftM (m := MetaM) (LibInt.Tac.readInt? e) with
  | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr k))
  | none =>
  match e.getAppFnArgs with
  | (``Int.ofNat, #[x]) => reifyN x
  | (``DetChain.CRing.add, #[_, _, a, b]) | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Int.add, #[a, b]) => bin .add ``E.add a b
  | (``DetChain.CRing.mul, #[_, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Int.mul, #[a, b]) => bin .mul ``E.mul a b
  | (``LibRing.sub, #[_, _, a, b]) | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Int.sub, #[a, b]) => bin .sub ``E.sub a b
  | (``DetChain.CRing.neg, #[_, _, a]) | (``Neg.neg, #[_, _, a]) | (``Int.neg, #[a]) => do
    let (x, ex) ← reifyZ a
    return (.neg x, mkApp (mkConst ``E.neg) ex)
  | (``DetChain.CRing.zero, #[_, _]) => return (.zero, mkConst ``E.zero)
  | (``DetChain.CRing.one, #[_, _]) => return (.one, mkConst ``E.one)
  | _ => atom

/-- Closes an equation lhs = rhs over intR by comparing normal forms (reading natural-number expressions inside Int.ofNat too). -/
def closeZ (g : MVarId) : MetaM Unit := do
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "lib_nat_lc: not an equation"
  let ((a, ea), as1) ← (reifyZ lhs).run #[]
  let ((b, eb), as2) ← (reifyZ rhs).run as1
  unless decide (nf a = nf b) do throwError "lib_nat_lc: normal forms differ (check the coefficients)"
  let intT := mkConst ``Int
  let K := mkConst ``LibInt.intR
  let lst ← mkListLit intT as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) intT K lst
  let nfa := mkApp (mkConst ``LibRing.nf) ea
  let nfb := mkApp (mkConst ``LibRing.nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``LibRing.sound) #[intT, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)

elab "lib_nat_lc" " [" hs:term,* "]" " [" cs:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "lib_nat_lc: goal is not an equation"
  let hsA := hs.getElems
  let csA := cs.getElems
  unless hsA.size == csA.size do throwError "lib_nat_lc: number of hypotheses and coefficients differ"
  let intT := mkConst ``Int
  let K := mkConst ``LibInt.intR
  let ofN (x : Expr) := mkApp (mkConst ``Int.ofNat) x
  let mut s : Expr ← mkAppOptM ``DetChain.CRing.zero #[intT, K]
  let mut hz : Array Expr := #[]
  for i in [0:hsA.size] do
    let hE ← elabTerm hsA[i]! none
    let hT ← zetaReduce (← instantiateMVars (← inferType hE))
    let some (_, a, b) := hT.consumeMData.eq? | throwError "lib_nat_lc: hypothesis is not an equation"
    let c ← zetaReduce (← elabTerm csA[i]! intT)
    let d ← mkAppOptM ``LibRing.sub #[intT, K, ofN a, ofN b]
    s ← mkAppOptM ``DetChain.CRing.add #[intT, K, s, ← mkAppOptM ``DetChain.CRing.mul #[intT, K, c, d]]
    -- sub ↑a ↑b = 0
    hz := hz.push (← mkAppOptM ``LibLC.sub_zero_of #[intT, K, ofN a, ofN b, ← mkAppM ``LibNatLC.cast_eq #[hE]])
  -- key : ↑lhs − ↑rhs = s
  let key ← mkFreshExprMVar (← mkEq (← mkAppOptM ``LibRing.sub #[intT, K, ofN lhs, ofN rhs]) s)
  closeZ key.mvarId!
  -- s = 0 : equal (by normalization) to the expression with each sub ↑aᵢ ↑bᵢ replaced by 0, which is 0
  let zero ← mkAppOptM ``DetChain.CRing.zero #[intT, K]
  let hsM ← mkFreshExprMVar (← mkEq s zero)
  let mut goal := hsM.mvarId!
  for h in hz do
    let r ← goal.rewrite (← goal.getType) h
    let g' ← goal.replaceTargetEq r.eNew r.eqProof
    goal := g'
  closeZ goal
  let pfZ ← mkAppOptM ``LibLC.close #[intT, K, ofN lhs, ofN rhs, s, key, hsM]
  g.assign (← mkAppM ``LibNatLC.of_int #[pfZ])
  replaceMainGoal []

end Tac

/-! ## Tests -/

/-- a + b = c, b = 2 ⇒ 2a + 4 = 2c (without subtraction). -/
theorem ex1 (a b c : Nat) (h1 : a + b = c) (h2 : b = 2) : 2 * a + 4 = 2 * c := by
  lib_nat_lc [h1, h2] [2, -2]

/-- Product hypothesis: x y = 6, x + y = 5 ⇒ x² + y² = 13. -/
theorem ex2 (x y : Nat) (h1 : x * y = 6) (h2 : x + y = 5) : x * x + y * y = 13 := by
  lib_nat_lc [h1, h2] [-2, Int.ofNat x + Int.ofNat y + 5]

/-- Powers (numeral exponents): a = b + 1 ⇒ a³ = b³ + 3b² + 3b + 1. -/
theorem ex3 (a b : Nat) (h : a = b + 1) : a ^ 3 = b ^ 3 + 3 * b ^ 2 + 3 * b + 1 := by
  lib_nat_lc [h] [Int.ofNat a * Int.ofNat a + Int.ofNat a * (Int.ofNat b + 1) + (Int.ofNat b + 1) * (Int.ofNat b + 1)]

/-- Wrong coefficients are rejected. -/
example (a b : Nat) (h : a = b + 1) : True := by
  have : a * a = b * b ∨ True := by
    fail_if_success (apply Or.inl; lib_nat_lc [h] [1])
    exact Or.inr trivial
  trivial

end LibNatLC

#print axioms LibNatLC.ex1
#print axioms LibNatLC.ex2
#print axioms LibNatLC.ex3

#print axioms LibNatLC.of_int
#print axioms LibNatLC.cast_eq

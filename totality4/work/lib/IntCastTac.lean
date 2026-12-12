/-
  lib/IntCastTac.lean — T46 shared library: tactic `lib_intc`.
    Same normalizer as `lib_int` (LibRing.nf over LibInt.intR), but a coercion `((n : Nat) : Int)` (Nat.cast) is read as
    `Int.ofNat n`, so casts of Nat sums and products are pushed through and `((N + 1 : Nat) : Int) = (N : Int) + 1`
    closes. A separate tactic so that `lib_int` and every file using it are unchanged.
  Lean 4 core only, no axioms (the proof term is LibRing.sound, checked by the kernel up to definitional unfolding).
-/
import lib.IntRing

namespace LibIntCast
open LibInt

namespace Tac
open Lean Meta Elab Tactic LibRing

partial def readInt? (e : Expr) : MetaM (Option Int) := do
  if let some n ← getIntValue? e then return some n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => return n.rawNatLit?.map Int.ofNat
  | (``Int.ofNat, #[n]) => return (← (evalNat n).run).map Int.ofNat
  | _ => return none

partial def reify (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reify a
    let (y, ey) ← reify b
    return (f x y, mkApp2 (mkConst n) ex ey)
  match ← liftM (m := MetaM) (readInt? e) with
  | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr k))
  | none =>
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Int.add, #[a, b]) => bin .add ``E.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Int.mul, #[a, b]) => bin .mul ``E.mul a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Int.sub, #[a, b]) => bin .sub ``E.sub a b
  | (``Neg.neg, #[_, _, a]) | (``Int.neg, #[a]) => do
    let (x, ex) ← reify a
    return (.neg x, mkApp (mkConst ``E.neg) ex)
  | (``Nat.cast, #[ty, _, x]) | (``NatCast.natCast, #[ty, _, x]) =>
    if ← liftM (m := MetaM) (isDefEq ty (mkConst ``Int)) then reify (mkApp (mkConst ``Int.ofNat) x) else atom
  | (``Int.ofNat, #[x]) =>
    -- ofNat (a + b) = ofNat a + ofNat b, ofNat (a · b) = ofNat a · ofNat b (definitionally)
    match x.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
      bin .add ``E.add (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
      bin .mul ``E.mul (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
    | _ => atom
  | (``LibRing.pw, #[_, _, a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reify a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | _ => atom

/-- Collect the integer powers x ^ k (k a numeral) in the goal. -/
partial def collectPows (e : Expr) (acc : Array (Expr × Nat)) : MetaM (Array (Expr × Nat)) := do
  let mut acc := acc
  match e.getAppFnArgs with
  | (``HPow.hPow, #[ty, nt, _, _, x, n]) =>
    if (← isDefEq ty (mkConst ``Int)) && (← isDefEq nt (mkConst ``Nat)) then
      if let some k ← (evalNat n).run then
        unless acc.any (fun p => p.1 == x && p.2 == k) do acc := acc.push (x, k)
    acc ← collectPows x acc
  | _ =>
    for a in e.getAppArgs do acc ← collectPows a acc
  return acc

/-- Prove x ^ k = pw intR x k (stated as ∀ y, by cases) and rewrite the goal. -/
def rewritePows (g : MVarId) : TacticM MVarId := do
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let pows ← collectPows t #[]
  let mut goal := g
  for (x, k) in pows do
    let stmt ← withLocalDeclD `y (mkConst ``Int) fun y => do
      let lhs ← mkAppM ``HPow.hPow #[y, mkNatLit k]
      let rhs := mkApp3 (mkConst ``LibRing.pw) (mkConst ``Int) (mkConst ``intR) y |>.app (mkNatLit k)
      mkForallFVars #[y] (← mkEq lhs rhs)
    let hm ← mkFreshExprSyntheticOpaqueMVar stmt
    let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run hm.mvarId!
      (evalTactic (← `(tactic| (intro y; cases y <;> rfl)))))
    let pf := mkApp hm x
    let r ← goal.rewrite (← goal.getType) pf
    goal ← goal.replaceTargetEq r.eNew r.eqProof
  return goal

/-- `lib_intc`: as `lib_int`, and also reads `((n : Nat) : Int)` as `Int.ofNat n` (pushing casts through + and ·); closes integer equalities (+, −, ·, negation, numerals, `x ^ numeral`, `LibRing.pw intR x n`) by comparing normal forms. -/
elab "lib_intc" : tactic => withMainContext do
  let g0 ← getMainGoal
  let g ← rewritePows g0
  g.withContext do
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_intc: goal is not an equality"
  unless ← isDefEq ty (mkConst ``Int) do throwError "lib_intc: not an Int equality"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless decide (nf a = nf b) do throwError "lib_intc: normal forms differ"
  let intT := mkConst ``Int
  let K := mkConst ``intR
  let lst ← mkListLit intT as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) intT K lst
  let nfa := mkApp (mkConst ``LibRing.nf) ea
  let nfb := mkApp (mkConst ``LibRing.nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``LibRing.sound) #[intT, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end Tac

theorem t1 (N : Nat) : Int.ofNat (N + 1) = (N : Int) + 1 := by lib_intc
theorem t2 (a b : Nat) (x : Int) : x * ((a * b + 1 : Nat) : Int) = x * (a : Int) * (b : Int) + x := by lib_intc
theorem t3 (N : Nat) : Int.ofNat 1 * Int.ofNat (N + 1) = ((N : Nat) : Int) + 1 := by lib_intc
theorem t4 (P X : Nat) : ((P + 3 : Nat) : Int) * ((X + 1 : Nat) : Int) - 1 = (P : Int) * X + P + 3 * X + 2 := by lib_intc

end LibIntCast

#print axioms LibIntCast.t1
#print axioms LibIntCast.t2
#print axioms LibIntCast.t3
#print axioms LibIntCast.t4

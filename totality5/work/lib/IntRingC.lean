/-
  lib/IntRingC.lean — T46 shared library: the fast integer tactic lib_intc (separate from lib_int, so modules that use
  lib_int are not rebuilt). lib_int expands natural-number + and · inside Int.ofNat into sums and products; with a
  square such as ofNat ((4j + 3)·(4j + 3)) and the unit-term constants of the LibRing normal form, the normal form
  becomes thousands of terms and the kernel check reports deep recursion (found in lang/SuperSing). lib_intc first
  reads every ofNat of a non-numeral as one atom (the old reading) and checks the normal forms; only when they differ
  does it fall back to the expanding reading of lib_int. The proof term is the same LibRing.sound, so no axioms.
    lib_intc; tests exC1 (the SuperSing shape), exC2 (needs the fallback), exC3
  Lean 4 core only (metaprogramming via import Lean), no axioms.
-/
import lib.IntRing

namespace LibIntC
open LibInt

namespace Tac
open Lean Meta Elab Tactic LibRing

/-- reify with ofNat of a non-numeral read as an atom when exp = false, expanded when exp = true. -/
partial def reifyC (exp : Bool) (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reifyC exp a
    let (y, ey) ← reifyC exp b
    return (f x y, mkApp2 (mkConst n) ex ey)
  match ← liftM (m := MetaM) (LibInt.Tac.readInt? e) with
  | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr k))
  | none =>
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Int.add, #[a, b]) => bin .add ``E.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Int.mul, #[a, b]) => bin .mul ``E.mul a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Int.sub, #[a, b]) => bin .sub ``E.sub a b
  | (``Neg.neg, #[_, _, a]) | (``Int.neg, #[a]) => do
    let (x, ex) ← reifyC exp a
    return (.neg x, mkApp (mkConst ``E.neg) ex)
  | (``Int.ofNat, #[x]) =>
    if exp then
      match x.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
        bin .add ``E.add (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
      | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
        bin .mul ``E.mul (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
      | _ => atom
    else atom
  | (``LibRing.pw, #[_, _, a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reifyC exp a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | _ => atom

/-- lib_intc: like lib_int, but ofNat of a compound is an atom first; the expanding reading only as a fallback. -/
elab "lib_intc" : tactic => withMainContext do
  let g0 ← getMainGoal
  let g ← LibInt.Tac.rewritePows g0
  g.withContext do
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_intc: goal is not an equality"
  unless ← isDefEq ty (mkConst ``Int) do throwError "lib_intc: not an Int equality"
  let ((a, ea), as1) ← (reifyC false lhs).run #[]
  let ((b, eb), as2) ← (reifyC false rhs).run as1
  let (ea, eb, as2) ← if decide (nf a = nf b) then pure (ea, eb, as2) else do
    let ((a', ea'), bs1) ← (reifyC true lhs).run #[]
    let ((b', eb'), bs2) ← (reifyC true rhs).run bs1
    unless decide (nf a' = nf b') do throwError "lib_intc: normal forms differ"
    pure (ea', eb', bs2)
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

/-! ## Tests -/

/-- The lang/SuperSing shape: lib_int reports kernel deep recursion here. -/
theorem exC1 (j : Nat) (a b : Int) :
    (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1) * (a * a + b * b + -1 * (4 * Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)))) = (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1) * (a * a + b * b) + -1 * (2 * (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) * ((1 + 1) * (Int.ofNat ((2 * (2 * j) + 1 + 1 + 1) * (2 * (2 * j) + 1 + 1 + 1)) + -1)))) := by
  lib_intc

/-- Needs the expanding reading (fallback). -/
theorem exC2 (a b : Nat) (x : Int) : x * Int.ofNat (a * b + 1) = x * Int.ofNat a * Int.ofNat b + x := by lib_intc

theorem exC3 (a b : Int) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by lib_intc

end LibIntC

#print axioms LibIntC.exC1
#print axioms LibIntC.exC2
#print axioms LibIntC.exC3

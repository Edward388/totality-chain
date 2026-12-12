/-
  lib/SOS.lean — T46 shared library, cycle 68: sum-of-squares certificates for integer inequalities, `lib_sos`.

      lib_sos [t₁, …, t_k]
  closes an integer goal a ≤ b via b − a = t₁² + … + t_k² (checked by lib_int) and "a sum of squares is nonnegative" (LibIntOrder.intPos).
  Forms that lib_nat_le cannot handle (2xy ≤ x² + y², small cases of Cauchy–Schwarz, etc.). A coefficient 2 is written by using the same term twice.
    le_of_sos         b − a = s, s ≥ 0 (cone) ⇒ a ≤ b

  Lean 4 core only (the tactic uses `import Lean`), no axioms.
-/
import lib.IntOrder

namespace LibSOS
open LibInt LibIntOrder

theorem le_of_sos {a b s : Int} (h : b - a = s) (hs : intPos.nn s) : a ≤ b :=
  (le_iff_core a b).2 (by show intPos.nn (b - a); rw [h]; exact hs)

namespace Tac
open Lean Meta Elab Tactic

elab "lib_sos" " [" ts:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let (a, b) ← match t.getAppFnArgs with
    | (``LE.le, #[_, _, a, b]) => pure (a, b)
    | _ => throwError "lib_sos: goal is not of the form a ≤ b"
  let intT := mkConst ``Int
  let tsA := ts.getElems
  if tsA.size == 0 then throwError "lib_sos: no terms"
  -- s = Σ tᵢ·tᵢ and its nonnegativity proof
  let mut s : Expr := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
  let mut first := true
  let mut pf : Expr := mkApp (mkConst ``Int.ofNat) (mkNatLit 0)
  for tm in tsA do
    let e ← zetaReduce (← elabTerm tm intT)
    let sq := mkApp2 (mkConst ``Int.mul) e e
    let psq ← mkAppM ``LibCS.Pos.nn_sq #[mkConst ``intPos, e]
    if first then
      s := sq; pf := psq; first := false
    else
      pf ← mkAppM ``LibCS.Pos.nn_add #[mkConst ``intPos, s, sq, pf, psq]
      s := mkApp2 (mkConst ``Int.add) s sq
  -- b − a = s via lib_int
  let eqT ← mkEq (← mkAppM ``HSub.hSub #[b, a]) s
  let hm ← mkFreshExprSyntheticOpaqueMVar eqT
  let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run hm.mvarId! (evalTactic (← `(tactic| lib_int))))
  g.assign (← mkAppM ``le_of_sos #[hm, pf])
  replaceMainGoal []

end Tac

/-! ## Tests -/

theorem ex1 (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by lib_sos [x - y]
/-- 2(ab + bc + ca) ≤ 2(a² + b² + c²): the difference is (a−b)² + (b−c)² + (c−a)². -/
theorem ex2 (a b c : Int) : 2 * (a * b + b * c + c * a) ≤ 2 * (a * a + b * b + c * c) := by
  lib_sos [a - b, b - c, c - a]
theorem ex3 (x : Int) : 0 ≤ x * x - 2 * x + 1 := by lib_sos [x - 1]

end LibSOS

#print axioms LibSOS.le_of_sos
#print axioms LibSOS.ex1
#print axioms LibSOS.ex2
#print axioms LibSOS.ex3

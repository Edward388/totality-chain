/-
  lib/LinCombZ.lean — T46 shared library, cycle 814 (G767 replaced): `lib_lcz` — the lib_ringz version of lib_lc (linear-combination certificates with large integer coefficients).
      lib_lcz K [h₁, …, hₙ] [c₁, …, cₙ]
  Checks lhs − rhs = Σ cᵢ·(aᵢ − bᵢ) with lib_ringz and closes using each aᵢ − bᵢ = 0 (reusing LibLC.close, LibLC.sub_zero_of).
  Lean 4 core only, no axioms.
-/
import lib.RingZ
import lib.LinComb

namespace LibLCZ
open DetChain LibRing

open Lean Meta Elab Tactic in
elab "lib_lcz " K:term:max " [" hs:term,* "]" " [" cs:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (R, lhs, rhs) := t.eq? | throwError "lib_lcz: goal is not an equation"
  let Ke ← elabTerm K none
  let hsA := hs.getElems
  let csA := cs.getElems
  unless hsA.size == csA.size do throwError "lib_lcz: number of hypotheses and coefficients differ"
  -- s = Σ cᵢ · (aᵢ − bᵢ)
  let mut s : Expr ← mkAppOptM ``DetChain.CRing.zero #[R, Ke]
  for i in [0:hsA.size] do
    let hE ← elabTerm hsA[i]! none
    let hT ← zetaReduce (← instantiateMVars (← inferType hE))
    let some (_, a, b) := hT.consumeMData.eq? | throwError "lib_lcz: hypothesis is not an equation"
    let c ← zetaReduce (← elabTerm csA[i]! R)
    let d ← mkAppOptM ``LibRing.sub #[R, Ke, a, b]
    let term ← mkAppOptM ``DetChain.CRing.mul #[R, Ke, c, d]
    s ← mkAppOptM ``DetChain.CRing.add #[R, Ke, s, term]
  let keyT ← mkEq (← mkAppOptM ``LibRing.sub #[R, Ke, lhs, rhs]) s
  let key ← mkFreshExprSyntheticOpaqueMVar keyT
  let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run key.mvarId! (evalTactic (← `(tactic| lib_ringz))))
  let zero ← mkAppOptM ``DetChain.CRing.zero #[R, Ke]
  let hsT ← mkEq s zero
  let hsM ← mkFreshExprSyntheticOpaqueMVar hsT
  -- rewrite each sub aᵢ bᵢ = 0 (expression-level rw, at the reduced type), then lib_ring
  let mut goal := hsM.mvarId!
  for h in hsA do
    let hE ← elabTerm h none
    let hT ← zetaReduce (← instantiateMVars (← inferType hE))
    let some (_, a, b) := hT.consumeMData.eq? | throwError "lib_lcz: hypothesis is not an equation"
    let pz ← mkAppOptM ``LibLC.sub_zero_of #[R, Ke, a, b, hE]
    let r ← goal.rewrite (← goal.getType) pz
    goal ← goal.replaceTargetEq r.eNew r.eqProof
  let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run goal (evalTactic (← `(tactic| lib_ringz))))
  g.assign (← mkAppOptM ``LibLC.close #[R, Ke, lhs, rhs, s, key, hsM])
  replaceMainGoal []


end LibLCZ

section Tests
open DetChain LibRing
variable {R : Type} (K : CRing R)

/-- Large coefficients: x = 12 ⇒ x³ = 1728. -/
theorem LibLCZ.ex_big (x : R) (h : x = castN K 12) : K.mul (K.mul x x) x = castN K 1728 := by
  lib_lcz K [h] [K.add (K.add (K.mul x x) (K.mul (castN K 12) x)) (castN K 144)]
end Tests

#print axioms LibLCZ.ex_big

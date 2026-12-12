/-
  ns/EnstStepV.lean — T37 cycle 1059 (goal G656b, piece i): the enstrophy step with an extra weight V ≥ 0, over a
  commutative ring with a nonnegative cone. For (1 + hνw_r) a'_r = a_r + h N_r:
    enst_stepV   ν Σ wV|a'|² + hν² Σ w²V|a'|² ≤ ν Σ wV|a|² + h Σ V|N|²
  (mode_step times V). With V = w = |k|² this is the H²-energy step νA' + hν²Σw³|a'|² ≤ νA + hΣw|N|².

  Lean 4 core plus ns/EnstStep.
-/
import ns.EnstStep

namespace EnstStepV
open DetChain NSChain LibRing DyadicLarge FourierGalerkin ForceBound EnstStep

section Gen
variable {R : Type} (K : CRing R) (P : Cone K) {I : Type}

theorem enst_stepV (l : List I) (h ν : R) (hh : P.nn h) (hν : P.nn ν) (w V : I → R) (hw : ∀ r, P.nn (w r))
    (hV : ∀ r, P.nn (V r)) (a' a N : I → V3 R) (hs : ∀ r, Step K h ν (w r) (a' r) (a r) (N r)) :
    Le K P (K.add (K.mul ν (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (K.mul (w r) (w r)) (V r)) (dot3 K (a' r) (a' r))) l)))
      (K.add (K.mul ν (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => K.mul (V r) (dot3 K (N r) (N r))) l))) := by
  have t := lsum_le K P _ _ (fun r => le_mul_nn K P (V r) _ _ (hV r)
    (mode_step K P h ν (w r) hh hν (hw r) (a' r) (a r) (N r) (hs r))) l
  have eL : lsum K (fun r => K.mul (V r) (K.add (K.mul (K.mul ν (w r)) (dot3 K (a' r) (a' r)))
      (K.mul (K.mul h (K.mul (K.mul ν ν) (K.mul (w r) (w r)))) (dot3 K (a' r) (a' r))))) l
      = K.add (K.mul ν (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a' r) (a' r))) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (K.mul (K.mul (w r) (w r)) (V r)) (dot3 K (a' r) (a' r))) l)) := by
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  have eR : lsum K (fun r => K.mul (V r) (K.add (K.mul (K.mul ν (w r)) (dot3 K (a r) (a r))) (K.mul h (dot3 K (N r) (N r))))) l
      = K.add (K.mul ν (lsum K (fun r => K.mul (K.mul (w r) (V r)) (dot3 K (a r) (a r))) l))
        (K.mul h (lsum K (fun r => K.mul (V r) (dot3 K (N r) (N r))) l)) := by
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]; exact lsum_ext K _ _ (fun r => by lib_ring) l
  rw [eL, eR] at t
  exact t

end Gen

end EnstStepV

#print axioms EnstStepV.enst_stepV

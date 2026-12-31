/-
  lang/FrobCurveJac1 — LGL Shimura steps E5/E9 (genus 1): the curve and its Jacobian have the same number of points
  over every F_(q^n). For one pair of roots r s = q (lang/FrobJacPair), the Lefschetz count of the curve
  (lang/FrobCurveN.nC) equals the order of the Jacobian over F_(q^n) (lang/FrobJacPair.prodP of the n-th powers):
      1 + q^n − (r^n + s^n) = (1 − r^n)(1 − s^n)                                                    (count_eq_jac)
  the point-count side of E ≅ Pic^0(E) (lang/AbelTors).
    count_eq_jac
  Lean 4 core plus lang/FrobCurveN; proofs by lib_ring, no axioms.
-/
import lang.FrobCurveN

namespace FrobCurveJac1

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **N_n(E) = #E(F_(q^n)) for genus 1.** -/
theorem count_eq_jac (q : R) (n : Nat) (p : R × R) (h : K.mul p.1 p.2 = q) :
    FrobCurveN.nC K q n [p] = FrobJacPair.prodP K (FrobJacPairN.powP K n [p]) := by
  show K.add (K.add K.one (FrobTrace2.powR K q n))
      (K.neg (K.add (K.add (FrobTrace2.powR K p.1 n) (FrobTrace2.powR K p.2 n)) K.zero))
    = K.mul (K.mul (K.add K.one (K.neg (FrobTrace2.powR K p.1 n))) (K.add K.one (K.neg (FrobTrace2.powR K p.2 n)))) K.one
  rw [← h, ← FrobJacPairN.powR_mul K p.1 p.2 n]
  lib_ring

end

end FrobCurveJac1

#print axioms FrobCurveJac1.count_eq_jac

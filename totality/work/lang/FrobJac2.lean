/-
  lang/FrobJac2 — LGL Shimura step E9 (genus 2: the order of the Jacobian from two point counts). For four Frobenius
  roots a, b, c, d,
      (1 − a)(1 − b)(1 − c)(1 − d) = 1 − e1 + e2 − e3 + e4                                    (jac_prod)
  and when they pair off (a c = b d = q; lang/FrobFunEq2), with N_1, N_2 the point counts (lang/FrobZeta2.nseq),
      2 (1 − a)(1 − b)(1 − c)(1 − d) = N_1^2 + N_2 − 2 q                                      (jac_count)
  i.e. #J(F_q) = P(1) = (N_1^2 + N_2)/2 − q for the Jacobian of a genus 2 curve, the classical formula, from
  lang/FrobCount2 (e1, 2 e2 from N_1, N_2).
    jac_prod, alg1, alg, jac_count
  Lean 4 core plus lang/FrobCount2 and lang/FrobFunEq2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobCount2
import lang.FrobFunEq2

namespace FrobJac2

open DetChain LibRing FrobPow4 FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- **(1 − a)(1 − b)(1 − c)(1 − d) = 1 − e1 + e2 − e3 + e4.** -/
theorem jac_prod (a b c d : R) :
    K.mul (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg b))) (K.add K.one (K.neg c))) (K.add K.one (K.neg d))
    = K.add (K.add (K.add (K.add K.one (K.neg (e1 K a b c d))) (e2 K a b c d)) (K.neg (e3 K a b c d))) (e4 K a b c d) := by
  show _ = K.add (K.add (K.add (K.add K.one (K.neg (K.add (K.add (K.add a b) c) d)))
      (K.add (K.add (K.add (K.add (K.add (K.mul a b) (K.mul a c)) (K.mul a d)) (K.mul b c)) (K.mul b d)) (K.mul c d)))
      (K.neg (K.add (K.add (K.add (K.mul (K.mul a b) c) (K.mul (K.mul a b) d)) (K.mul (K.mul a c) d)) (K.mul (K.mul b c) d))))
      (K.mul (K.mul (K.mul a b) c) d)
  lib_ring

theorem alg1 (E F q : R) :
    K.add (K.add (K.add (K.add (K.add K.one (K.neg E)) F) (K.neg (K.mul q E))) (K.mul q q))
      (K.add (K.add (K.add (K.add K.one (K.neg E)) F) (K.neg (K.mul q E))) (K.mul q q))
    = K.add (K.add (K.add (K.add (K.add K.one K.one) (K.neg (K.add E E))) (K.neg (K.add (K.mul q E) (K.mul q E))))
        (K.add (K.mul q q) (K.mul q q))) (K.add F F) := by lib_ring

theorem alg (E F q N1 N2 : R) (hE : E = K.add (K.add K.one q) (K.neg N1))
    (hF : K.add F F = K.add (K.mul E E) (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg N2)))) :
    K.add (K.add (K.add (K.add (K.add K.one (K.neg E)) F) (K.neg (K.mul q E))) (K.mul q q))
      (K.add (K.add (K.add (K.add K.one (K.neg E)) F) (K.neg (K.mul q E))) (K.mul q q))
    = K.add (K.add (K.mul N1 N1) N2) (K.neg (K.add q q)) := by
  rw [alg1 K E F q, hF, hE]
  lib_ring

/-- **2 #J(F_q) = N_1^2 + N_2 − 2 q.** -/
theorem jac_count (q a b c d : R) (hac : K.mul a c = q) (hbd : K.mul b d = q) :
    K.add (K.mul (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg b))) (K.add K.one (K.neg c))) (K.add K.one (K.neg d)))
      (K.mul (K.mul (K.mul (K.add K.one (K.neg a)) (K.add K.one (K.neg b))) (K.add K.one (K.neg c))) (K.add K.one (K.neg d)))
    = K.add (K.add (K.mul (nseq K q a b c d 1) (nseq K q a b c d 1)) (nseq K q a b c d 2)) (K.neg (K.add q q)) := by
  rw [jac_prod, FrobFunEq2.fe_e3 K a b c d q hac hbd, FrobFunEq2.fe_e4 K a b c d q hac hbd]
  exact alg K (e1 K a b c d) (e2 K a b c d) q (nseq K q a b c d 1) (nseq K q a b c d 2)
    (FrobCount2.count_e1 K q a b c d) (FrobCount2.count_e2 K q a b c d)

end

end FrobJac2

#print axioms FrobJac2.jac_prod
#print axioms FrobJac2.alg1
#print axioms FrobJac2.alg
#print axioms FrobJac2.jac_count

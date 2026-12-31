/-
  lang/FrobCount2 — LGL Shimura step E9 (genus 2: the first two point counts give the characteristic polynomial). With
  N_n = 1 + q^n − s_n (lang/FrobZeta2.nseq) and s_n the power sums of the four Frobenius roots (lang/FrobPow4),
      e1 = 1 + q − N_1,        2 e2 = e1^2 − (1 + q^2 − N_2)                                   (count_e1, count_e2)
  so N_1 and N_2 fix e1 and 2 e2; with the functional equation e3 = q e1, e4 = q^2 (lang/FrobFunEq2) they fix the whole
  characteristic polynomial X^4 − e1 X^3 + e2 X^2 − q e1 X + q^2 (when 2 is a unit), and by lang/FrobZeta2 every N_n.
    count_e1, count_e2
  Lean 4 core plus lang/FrobZeta2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobZeta2

namespace FrobCount2

open DetChain LibRing FrobPow4 FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- **e1 = 1 + q − N_1.** -/
theorem count_e1 (q a b c d : R) :
    e1 K a b c d = K.add (K.add K.one q) (K.neg (nseq K q a b c d 1)) := by
  show e1 K a b c d = K.add (K.add K.one q)
    (K.neg (K.add (K.add (K.mul K.one K.one) (K.mul K.one q)) (K.neg (ps K a b c d 1))))
  rw [ps1]
  generalize e1 K a b c d = E
  lib_ring

/-- **2 e2 = e1^2 − (1 + q^2 − N_2).** -/
theorem count_e2 (q a b c d : R) :
    K.add (e2 K a b c d) (e2 K a b c d) = K.add (K.mul (e1 K a b c d) (e1 K a b c d))
      (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (nseq K q a b c d 2)))) := by
  show K.add (e2 K a b c d) (e2 K a b c d) = K.add (K.mul (e1 K a b c d) (e1 K a b c d))
      (K.neg (K.add (K.add K.one (K.mul q q)) (K.neg (K.add (K.add (K.mul (K.mul K.one K.one) K.one)
        (K.mul (K.mul K.one q) q)) (K.neg (ps K a b c d 2))))))
  rw [ps2]
  generalize e1 K a b c d = E
  generalize e2 K a b c d = F
  lib_ring

end

end FrobCount2

#print axioms FrobCount2.count_e1
#print axioms FrobCount2.count_e2

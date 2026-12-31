/-
  lang/FrobTwist2 — LGL Shimura step E9 (genus 2: the quadratic twist). The quadratic twist of a genus 2 curve has
  Frobenius roots −a, −b, −c, −d, so its point counts N'_n = 1 + q^n − Σ (−α)^n satisfy
      N'_1 + N_1 = 2 (1 + q),        N'_2 = N_2                                                 (twist_N1, twist_N2)
  (power sums of odd index change sign, of even index stay). With lang/FrobCount2 the twist has e1' = −e1, e2' = e2.
    twist_N1, twist_N2
  Lean 4 core plus lang/FrobZeta2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobZeta2

namespace FrobTwist2

open DetChain LibRing FrobPow4 FrobZeta2

section
variable {R : Type} (K : CRing R)

/-- **N'_1 + N_1 = 2 (1 + q).** -/
theorem twist_N1 (q a b c d : R) :
    K.add (nseq K q (K.neg a) (K.neg b) (K.neg c) (K.neg d) 1) (nseq K q a b c d 1)
    = K.add (K.add K.one q) (K.add K.one q) := by
  show K.add (K.add (K.add (K.mul K.one K.one) (K.mul K.one q))
      (K.neg (K.add (K.add (K.add (K.mul K.one (K.neg a)) (K.mul K.one (K.neg b))) (K.mul K.one (K.neg c))) (K.mul K.one (K.neg d)))))
    (K.add (K.add (K.mul K.one K.one) (K.mul K.one q))
      (K.neg (K.add (K.add (K.add (K.mul K.one a) (K.mul K.one b)) (K.mul K.one c)) (K.mul K.one d))))
    = K.add (K.add K.one q) (K.add K.one q)
  lib_ring

/-- **N'_2 = N_2.** -/
theorem twist_N2 (q a b c d : R) :
    nseq K q (K.neg a) (K.neg b) (K.neg c) (K.neg d) 2 = nseq K q a b c d 2 := by
  show K.add (K.add (K.mul (K.mul K.one K.one) K.one) (K.mul (K.mul K.one q) q))
      (K.neg (K.add (K.add (K.add (K.mul (K.mul K.one (K.neg a)) (K.neg a)) (K.mul (K.mul K.one (K.neg b)) (K.neg b)))
        (K.mul (K.mul K.one (K.neg c)) (K.neg c))) (K.mul (K.mul K.one (K.neg d)) (K.neg d))))
    = K.add (K.add (K.mul (K.mul K.one K.one) K.one) (K.mul (K.mul K.one q) q))
      (K.neg (K.add (K.add (K.add (K.mul (K.mul K.one a) a) (K.mul (K.mul K.one b) b))
        (K.mul (K.mul K.one c) c)) (K.mul (K.mul K.one d) d)))
  lib_ring

end

end FrobTwist2

#print axioms FrobTwist2.twist_N1
#print axioms FrobTwist2.twist_N2

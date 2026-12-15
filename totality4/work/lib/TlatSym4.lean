/-
  lib/TlatSym4.lean — T46 shared library: the Euler factor of Sym^4 of a degree-2 parameter. With a = al + be and
  d = al*be, the five roots al^4, al^3 be, al^2 be^2, al be^3, be^4 have elementary symmetric functions
    e_1 = a^4 - 3a^2 d + d^2                       (= st(4) at k = 1, lib/TlatSymTable)
    e_2 = a^6 d - 5a^4 d^2 + 7a^2 d^3 - 2d^4
    e_3 = d^2 e_2,  e_4 = d^6 e_1,  e_5 = d^10     (the functional equation of the factor)
  so the factor is 1 - e_1 y + e_2 y^2 - d^2 e_2 y^3 + d^6 e_1 y^4 - d^10 y^5. Every coefficient is checked by
  lib_ring after substituting a and d, so none of them is taken on trust.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymTable

namespace LibTlatSym4
open DetChain LibRing

section
variable {V : Type} (K : CRing V)

/-- **e_1 = a^4 - 3a^2 d + d^2.** -/
theorem e1_val (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be))
      = (K.add (K.add (K.mul (K.mul (K.mul a a) a) a) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a a)) d))) (K.mul d d)) := by
  rw [ha, hd]; lib_ring

/-- **e_2 = a^6 d - 5a^4 d^2 + 7a^2 d^3 - 2d^4.** -/
theorem e2_val (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) be) be))) (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al be) be) be))) (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul al al) be) be))) (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul al be) be) be))) (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul al al) be) be) (K.mul (K.mul (K.mul al be) be) be))) (K.mul (K.mul (K.mul (K.mul al al) be) be) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul al be) be) be) (K.mul (K.mul (K.mul be be) be) be)))
      = (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul a a) a) a) a) a) d) (K.neg (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul a a) a) a)) (K.mul d d)))) (K.mul (K.mul (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) (K.mul a a)) (K.mul (K.mul d d) d))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul d d) d) d)))) := by
  rw [ha, hd]; lib_ring

/-- **e_3 = d^2 e_2 (the functional equation).** -/
theorem e3_val (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul al al) be) be) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be)))
      = (K.mul (K.mul d d) (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul a a) a) a) a) a) d) (K.neg (K.mul (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) (K.mul (K.mul (K.mul a a) a) a)) (K.mul d d)))) (K.mul (K.mul (K.add (K.add (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one) K.one) K.one) (K.mul a a)) (K.mul (K.mul d d) d))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul d d) d) d))))) := by
  rw [ha, hd]; lib_ring

/-- **e_4 = d^6 e_1 (the functional equation).** -/
theorem e4_val (al be a d : V) (ha : a = K.add al be) (hd : d = K.mul al be) :
    (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be))) (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) be) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be)))
      = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d) d) d) (K.add (K.add (K.mul (K.mul (K.mul a a) a) a) (K.neg (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul a a)) d))) (K.mul d d))) := by
  rw [ha, hd]; lib_ring

/-- **e_5 = d^10.** -/
theorem e5_val (al be d : V) (hd : d = K.mul al be) :
    (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul al al) al) al) (K.mul (K.mul (K.mul al al) al) be)) (K.mul (K.mul (K.mul al al) be) be)) (K.mul (K.mul (K.mul al be) be) be)) (K.mul (K.mul (K.mul be be) be) be))
      = (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul d d) d) d) d) d) d) d) d) d) := by
  rw [hd]; lib_ring

end

end LibTlatSym4

#print axioms LibTlatSym4.e1_val
#print axioms LibTlatSym4.e2_val
#print axioms LibTlatSym4.e3_val
#print axioms LibTlatSym4.e4_val
#print axioms LibTlatSym4.e5_val

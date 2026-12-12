/-
  ym/VHeadPow — T45, G56e-4b5f (a), pair route (4b5f-6e, step e8b-L1, second piece): the Boole-8 head sums of
  G = VPairBoole.Gq with every term written as one power of Z (VGqPow.gq_pow):
      hsum_pow   hsum(G; b) = hsum(r ↦ P3(r)·Z^{2a·r + r²}; b)
  Lean 4 core only, no axioms.
-/
import ym.VGqPow
import ym.VHead8

namespace VHeadPow

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

/-- the term P3(r)·Z^{2a·r + r²} -/
def T (Z A B : R) (a r : Nat) : R :=
  K.mul (VPairRem.P3 K (K.add A (K.neg (K.mul B (K.mul (cN K a) (cN K a)))))
    (K.neg (K.mul (K.mul (cN K 2) (cN K a)) B)) (K.neg B) r) (pwR K Z (2 * a * r + r * r))

/-- **the head sums as Z-powers** -/
theorem hsum_pow (Z A B : R) (a b : Nat) :
    VHead8.hsum K (VPairBoole.Gq K Z A B a) b = VHead8.hsum K (T K Z A B a) b := by
  unfold VHead8.hsum
  rw [VGqPow.gq_pow K Z A B a b, VGqPow.gq_pow K Z A B a (b + 1), VGqPow.gq_pow K Z A B a (b + 2),
    VGqPow.gq_pow K Z A B a (b + 3), VGqPow.gq_pow K Z A B a (b + 4), VGqPow.gq_pow K Z A B a (b + 5),
    VGqPow.gq_pow K Z A B a (b + 6), VGqPow.gq_pow K Z A B a (b + 7)]
  all_goals rfl

end VHeadPow

#print axioms VHeadPow.hsum_pow

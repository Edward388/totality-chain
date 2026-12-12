/-
  ym/TeleSum — T45, G56e-4b: telescoped lower bound for the step-2 window sums of g(k) = 2k·y^{k²}:
    sum_lo   (1 − y²)·Σ_{e<m} 2(j+2e+1)·y^{(j+2e+1)²} ≤ y^{j²} − y^{(j+2m)²}        (0 ≤ y ≤ 1)
  obtained by summing TeleAM.tele along k = j, j+2, …, j+2m−2.
  Lean 4 core only, no axioms.
-/
import ym.TeleAM

namespace TeleSum

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def gT (y : R) (j e : Nat) : R := K.mul (cN K (2 * (j + 2 * e + 1))) (pwR K y ((j + 2 * e + 1) * (j + 2 * e + 1)))

theorem sum_lo (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (j : Nat) :
    ∀ m, O.le (K.mul (K.add K.one (K.neg (K.mul y y))) (QBinom.sumN K (gT K y j) m))
      (K.add (pwR K y (j * j)) (K.neg (pwR K y ((j + 2 * m) * (j + 2 * m)))))
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.mul (K.add K.one (K.neg (K.mul y y))) K.zero = K.add (pwR K y (j * j)) (K.neg (pwR K y (j * j)))
    generalize pwR K y (j * j) = a
    lib_ring
  | m + 1 => by
    have ih := sum_lo h1 y hy0 hy1 j m
    have t := TeleAM.tele K O h1 y hy0 hy1 (j + 2 * m)
    have s := O.add_le_add _ _ _ _ ih t
    rw [show j + 2 * (m + 1) = j + 2 * m + 2 by lib_nat]
    show O.le (K.mul (K.add K.one (K.neg (K.mul y y))) (K.add (QBinom.sumN K (gT K y j) m) (gT K y j m))) _
    have gm : gT K y j m = K.mul (cN K (2 * (j + 2 * m + 1))) (pwR K y ((j + 2 * m + 1) * (j + 2 * m + 1))) := rfl
    rw [gm]
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize QBinom.sumN K (gT K y j) m = S
      generalize cN K (2 * (j + 2 * m + 1)) = c; generalize pwR K y ((j + 2 * m + 1) * (j + 2 * m + 1)) = b
      lib_ring
    · generalize pwR K y (j * j) = a; generalize pwR K y ((j + 2 * m) * (j + 2 * m)) = b
      generalize pwR K y ((j + 2 * m + 2) * (j + 2 * m + 2)) = c
      lib_ring

end TeleSum

#print axioms TeleSum.sum_lo

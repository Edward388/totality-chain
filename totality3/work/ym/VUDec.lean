/-
  ym/VUDec — T45, G56e-4b5f (a): the u gap decreases in j once the antidiagonal decreases are nonnegative in pairs.
      ugap j = (Σ_{e<n} g(j+2e+1))² − (Σ_{e<n} g(j+2e))(Σ_{e<n} g(j+2e+2)),
      D j T  = anti_T B_j − anti_T B_{j+1}   (B_j the box summand of VTrunc for a = g(j + ·)),
      (∀ t < n, 0 ≤ D j (2t) + D j (2t+1))  ⇒  ugap (j+1) ≤ ugap j                   (udec)
  Lean 4 core only, no axioms.
-/
import ym.VTrunc
import ym.VPairSum
import ym.VFour

namespace VUDec

open YMChain LinkIntegral HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ugap (y : R) (n j : Nat) : R :=
  K.add (K.mul (QBinom.sumN K (fun e => VFourG.g K y (j + (2 * e + 1))) n) (QBinom.sumN K (fun e => VFourG.g K y (j + (2 * e + 1))) n))
    (K.neg (K.mul (QBinom.sumN K (fun e => VFourG.g K y (j + 2 * e)) n) (QBinom.sumN K (fun e => VFourG.g K y (j + (2 * e + 2))) n)))

def D (y : R) (n j T : Nat) : R :=
  K.add (anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) T) (K.neg (anti K (VTrunc.B K (fun i => VFourG.g K y (j + 1 + i)) n) T))

theorem ugap_anti (y : R) (n j : Nat) :
    ugap K y n j = QBinom.sumN K (fun T => anti K (VTrunc.B K (fun i => VFourG.g K y (j + i)) n) T) (2 * n) :=
  VAnti.gap_anti K (fun i => VFourG.g K y (j + i)) n

theorem udec (y : R) (n j : Nat) (h : ∀ t, t < n → O.le K.zero (K.add (D K y n j (2 * t)) (D K y n j (2 * t + 1)))) :
    O.le (ugap K y n (j + 1)) (ugap K y n j) := by
  apply VFour.le_of_sub K O
  rw [ugap_anti, ugap_anti, VGap.sum_sub K]
  exact VPairSum.pair_nn K O _ n h

end VUDec

#print axioms VUDec.ugap_anti
#print axioms VUDec.udec

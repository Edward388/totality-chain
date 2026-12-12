/-
  ym/HeatClass — T45, G44 (route 6b start): the heat kernel Y_n = (n+1)q^{n(n+2)} lies in the flow class:
  a_n = q^{n(n+2)} is nonincreasing and log-concave (a_{n-1}a_{n+1} = q² a_n²), and Y is v-monotone with the base
  condition (HalfRatio.heat_VV, heat_TV0). Lean 4 core only, no axioms.
-/
import ym.DimRow

namespace HeatClass

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def ah (q : R) (n : Nat) : R := pwR K q (n * (n + 2))

theorem pw_le_one (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) : ∀ k, O.le (pwR K q k) K.one
  | 0 => O.le_refl _
  | k + 1 => by
    show O.le (K.mul (pwR K q k) q) K.one
    have := O.mul_le_mul_right _ _ _ (pw_le_one q hq0 hq1 k) hq0
    rw [K.one_mul] at this; exact O.le_trans _ _ _ this hq1

theorem ah_dec (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (n : Nat) :
    O.le (ah K q (n + 1)) (ah K q n) := by
  unfold ah
  rw [show (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) by lib_nat, GKS.pwR_add]
  have := O.mul_le_mul_right _ _ _ (pw_le_one K O q hq0 hq1 (2 * n + 3)) (AreaLower.pw_nn K O q hq0 h1 (n * (n + 2)))
  rw [K.one_mul, K.mul_comm] at this; exact this

theorem ah_lc (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (n : Nat) :
    O.le (K.mul (ah K q n) (ah K q (n + 2))) (K.mul (ah K q (n + 1)) (ah K q (n + 1))) := by
  unfold ah
  rw [← GKS.pwR_add, ← GKS.pwR_add,
    show n * (n + 2) + (n + 2) * (n + 2 + 2) = ((n + 1) * (n + 1 + 2) + (n + 1) * (n + 1 + 2)) + 2 by lib_nat, GKS.pwR_add]
  have := O.mul_le_mul_right _ _ _ (pw_le_one K O q hq0 hq1 2) (AreaLower.pw_nn K O q hq0 h1 ((n + 1) * (n + 1 + 2) + (n + 1) * (n + 1 + 2)))
  rw [K.one_mul, K.mul_comm] at this; exact this

end HeatClass

#print axioms HeatClass.ah_dec
#print axioms HeatClass.ah_lc

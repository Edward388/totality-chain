/-
  ym/HeatLRUpperK — T45, G60 piece (b): the upper LR comparison of HeatUpperLR2 in the LRat form of DecLR:
  for 0 ≤ Q, 2Q ≤ 1, every truncation L and every n,
    LRat (C(hH Q, L)) K_Q n,   K_Q(n) = (n+1) Q^{n(n+2)},
  i.e. C_{n+1} K_Q(n) ≤ C_n K_Q(n+1): the heat product H·H (H = K_{Q²}) lies below K_Q in likelihood-ratio order.
  Lean 4 core only, no axioms.
-/
import ym.HeatUpperLR2
import ym.DecLR

namespace HeatLRUpperK

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (Q : R)

/-- the untruncated heat sequence K_Q(n) = (n+1) Q^{n(n+2)} -/
def kQ (n : Nat) : R := K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))

theorem kQ_nn (h1 : O.le K.zero K.one) (hQ0 : O.le K.zero Q) (n : Nat) : O.le K.zero (kQ K Q n) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _)

/-- **G60 (b)**: H·H ≼_LR K_Q for 0 ≤ Q ≤ 1/2, every truncation, every n -/
theorem lr_upper (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (hQ0 : O.le K.zero Q)
    (h2Q : O.le (K.mul (cN K 2) Q) K.one) (L n : Nat) :
    DecLR.LRat K O (C K (hH K Q) L) (kQ K Q) n := by
  unfold DecLR.LRat kQ
  have u := HeatUpperLR2.upper_lr2 K O Q h1 h10 hQ0 h2Q n L
  have p0 := AreaLower.pw_nn K O Q hQ0 h1 (n * (n + 2))
  have v := O.mul_le_mul_right _ _ (pwR K Q (n * (n + 2))) u p0
  have eE : (n + 1) * (n + 1 + 2) = n * (n + 2) + (2 * n + 3) := by lib_nat
  rw [eE, GKS.pwR_add K Q (n * (n + 2)) (2 * n + 3), show n + 1 + 1 = n + 2 from rfl]
  rw [show K.mul (K.mul (cN K (n + 1)) (C K (hH K Q) L (n + 1))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L (n + 1)) (K.mul (cN K (n + 1)) (pwR K Q (n * (n + 2)))) by lib_ring,
    show K.mul (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (C K (hH K Q) L n))) (pwR K Q (n * (n + 2)))
      = K.mul (C K (hH K Q) L n) (K.mul (cN K (n + 2)) (K.mul (pwR K Q (n * (n + 2))) (pwR K Q (2 * n + 3)))) by lib_ring] at v
  exact v

end HeatLRUpperK

#print axioms HeatLRUpperK.kQ_nn
#print axioms HeatLRUpperK.lr_upper

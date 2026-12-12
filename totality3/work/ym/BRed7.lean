/-
  ym/BRed7 — T45, G56e-4b2: comparison (B) of UMid reduced with the order-7 binomial truncation (BonfK.Tr _ 7).
  With y = Q², k = j + 2e, P_e = Q^{2k² + 4j + 2}:
    term_lo   2·P_e·(1 − (k+1)(1 − Tr(4e) 7)) ≤ FF(k+1) − Q^{4j+2}·FF(k)
              (exact: FF(k+1) − Q^{4j+2}FF(k) = 2P_e(1 − (k+1)(1 − y^{4e})), then BonfK.lo_odd: y^{4e} ≥ Tr(4e) 7)
    b_red     Σ_{e<n} (that term) ≥ 0   ⇒   Q^{4j+2}·W_n(j) ≤ W_n(j+1)        (comparison (B))
  This is the summand whose telescoping condition is certified for j ≥ 1 by B2Link·B2Box·B2Cover.
  Lean 4 core only, no axioms.
-/
import ym.DiagWin
import ym.ThetaLow
import ym.N0CellC
import ym.HeatGoodL
import ym.DiagCIg
import ym.BonfK

namespace BRed7

open YMChain LinkIntegral SU2Char DiagStep

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the weighted term 2·P_e·(1 − (k+1)(1 − Tr(4e) 7)), Tr _ 7 the order-5 truncation -/
def bT (Q : R) (j e : Nat) : R :=
  K.mul (K.mul (cN K 2) (pwR K Q (2 * (2 * e + j) * (2 * e + j) + (4 * j + 2))))
    (K.add K.one (K.neg (K.mul (K.add (cN K (2 * e + j)) K.one) (K.add K.one (K.neg (BonfK.Tr K (pwR K Q 2) (4 * e) 7))))))

theorem term_lo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j e : Nat) :
    O.le (bT K Q j e) (K.add (FF K Q (2 * e + (j + 1))) (K.neg (K.mul (pwR K Q (4 * j + 2)) (FF K Q (2 * e + j))))) := by
  have y0 : O.le K.zero (pwR K Q 2) := AreaLower.pw_nn K O Q hQ0 h1 2
  have y1 : O.le (pwR K Q 2) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 2
  have bn := AltSum.le_sub K O _ _ (BonfK.lo_odd K O h1 (pwR K Q 2) y0 y1 (4 * e) 3)
  rw [show 2 * 3 + 1 = 7 from rfl] at bn
  rw [Migdal.pw_pw, show 2 * (4 * e) = 8 * e by lib_nat] at bn
  have Yb : O.le (K.add K.one (K.neg (pwR K Q (8 * e)))) (K.add K.one (K.neg (BonfK.Tr K (pwR K Q 2) (4 * e) 7))) := by
    have s := O.add_le_add _ _ _ _ bn
      (O.le_refl (K.add (K.add K.one (K.neg (BonfK.Tr K (pwR K Q 2) (4 * e) 7))) (K.neg (K.add (pwR K Q (8 * e)) (K.neg (BonfK.Tr K (pwR K Q 2) (4 * e) 7))))))
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · generalize pwR K Q (8 * e) = p; generalize BonfK.Tr K (pwR K Q 2) (4 * e) 7 = t; lib_ring
    · generalize pwR K Q (8 * e) = p; generalize BonfK.Tr K (pwR K Q 2) (4 * e) 7 = t; lib_ring
  have hk : O.le K.zero (K.add (cN K (2 * e + j)) K.one) :=
    HeatGoodL.add_nn K O _ _ (SU2CharExp.cN_nn K O h1 _) h1
  have hC : O.le K.zero (K.mul (K.add K.one K.one) (K.mul (pwR K Q (2 * (2 * e + j) * (2 * e + j))) (pwR K Q (4 * j + 2)))) :=
    O.mul_nonneg _ _ (HeatGoodL.add_nn K O _ _ h1 h1)
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O Q hQ0 h1 _) (AreaLower.pw_nn K O Q hQ0 h1 _))
  have st := N0CellC.mul_le_l K O _ _ _ hC (N0CellC.mul_le_l K O _ _ _ hk Yb)
  have s := O.add_le_add _ _ _ _ st (O.le_refl (K.add (K.mul (K.add K.one K.one)
    (K.mul (pwR K Q (2 * (2 * e + j) * (2 * e + j))) (pwR K Q (4 * j + 2))))
    (K.neg (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul (pwR K Q (2 * (2 * e + j) * (2 * e + j))) (pwR K Q (4 * j + 2))))
        (K.mul (K.add (cN K (2 * e + j)) K.one) (K.add K.one (K.neg (pwR K Q (8 * e))))))
      (K.mul (K.mul (K.add K.one K.one) (K.mul (pwR K Q (2 * (2 * e + j) * (2 * e + j))) (pwR K Q (4 * j + 2))))
        (K.mul (K.add (cN K (2 * e + j)) K.one) (K.add K.one (K.neg (BonfK.Tr K (pwR K Q 2) (4 * e) 7)))))))))
  have c2 : cN K 2 = K.add K.one K.one := by unfold cN; lib_ring
  unfold bT FF
  rw [DiagStep.pw_split K Q (2 * (2 * e + j) * (2 * e + j) + (4 * j + 2)) (8 * e) (2 * (2 * e + (j + 1)) * (2 * e + (j + 1)))
      (by lib_nat),
    DiagStep.pw_split K Q (2 * (2 * e + j) * (2 * e + j)) (4 * j + 2) _ rfl,
    DiagStep.cN_split K 2 (2 * e + (j + 1)) _ rfl, DiagStep.cN_split K 2 (2 * e + j) _ rfl,
    DiagStep.cN_sum K (2 * e + j) 1 (2 * e + (j + 1)) (by lib_nat), c2]
  have c1 : cN K 1 = K.one := by unfold cN; lib_ring
  rw [c1]
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize pwR K Q (2 * (2 * e + j) * (2 * e + j)) = A; generalize pwR K Q (4 * j + 2) = B
    generalize pwR K Q (8 * e) = Y; generalize BonfK.Tr K (pwR K Q 2) (4 * e) 7 = t
    generalize cN K (2 * e + j) = m
    lib_ring
  · generalize pwR K Q (2 * (2 * e + j) * (2 * e + j)) = A; generalize pwR K Q (4 * j + 2) = B
    generalize pwR K Q (8 * e) = Y; generalize BonfK.Tr K (pwR K Q 2) (4 * e) 7 = t
    generalize cN K (2 * e + j) = m
    lib_ring

/-- sum of the termwise bound -/
theorem sum_lo (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j : Nat) : ∀ n,
    O.le (QBinom.sumN K (bT K Q j) n)
      (K.add (DiagWin.Ew K Q (j + 1) n) (K.neg (K.mul (pwR K Q (4 * j + 2)) (DiagWin.Ew K Q j n))))
  | 0 => by
    refine N0Close.le_eq K O _ _ ?_
    show K.zero = K.add K.zero (K.neg (K.mul (pwR K Q (4 * j + 2)) K.zero))
    lib_ring
  | n + 1 => by
    have s := O.add_le_add _ _ _ _ (sum_lo h1 Q hQ0 hQ1 j n) (term_lo K O h1 Q hQ0 hQ1 j n)
    refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
    show _ = K.add (K.add (DiagWin.Ew K Q (j + 1) n) (FF K Q (2 * n + (j + 1))))
      (K.neg (K.mul (pwR K Q (4 * j + 2)) (K.add (DiagWin.Ew K Q j n) (FF K Q (2 * n + j)))))
    generalize DiagWin.Ew K Q (j + 1) n = a; generalize DiagWin.Ew K Q j n = b
    generalize FF K Q (2 * n + (j + 1)) = x; generalize FF K Q (2 * n + j) = z; generalize pwR K Q (4 * j + 2) = t
    lib_ring

/-- **comparison (B) from the weighted sum** -/
theorem b_red (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j n : Nat)
    (hF : O.le K.zero (QBinom.sumN K (bT K Q j) n)) :
    O.le (K.mul (pwR K Q (4 * j + 2)) (DiagWin.Ew K Q j n)) (DiagWin.Ew K Q (j + 1) n) :=
  DiagCIg.le_of_sub K O _ _ (O.le_trans _ _ _ hF (sum_lo K O h1 Q hQ0 hQ1 j n))

end BRed7

#print axioms BRed7.term_lo
#print axioms BRed7.sum_lo
#print axioms BRed7.b_red

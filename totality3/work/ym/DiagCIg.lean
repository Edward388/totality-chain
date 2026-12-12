/-
  ym/DiagCIg — T45, G56e-1: the reduced cross inequality CI of DiagStep for every 0 ≤ Q ≤ 1, under the single
  condition (2c+4)Q^{4c+7}·Q^{4w+10}·(2w+6) ≤ (2c+3)(2w+4) (true as soon as Q^{4c+4w+17} ≤ 1/2).
      CI:  (2c+4)Q^{4c+7}(Dp − Dm) ≤ (2c+3)(Yp − Ym)
  With A₂ = 2w+4c+8, a = 2w+4, U = Q^{8c+4}: Dp = (A₂a + 8c+4)Q^{4w+10}, Dm = A₂a Q^{4w+10}U, Yp = A₂(a−2) + 8c+8,
  Ym = A₂(a−2)Q⁴U.  Split by the sign of (2c+4)Q^{4c+4w+17}a − (2c+3)(a−2): termwise in one case; in the other the
  bracket identity a(A₂a + 8c+4) = (a+2)(A₂(a−2) + 8c+8) closes it.  Lean 4 core only, no axioms.
-/
import ym.DiagStep
import ym.HeatGoodL

namespace DiagCIg

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem le_of_sub (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have s := O.add_le_add _ _ _ _ (O.le_refl a) h
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- the algebraic core of CI with all quantities as atoms -/
theorem ci_alg (k k' V G U q4 A2 a am a2 n4 n8 : R)
    (hk : O.le K.zero k) (hk' : O.le K.zero k') (hV0 : O.le K.zero V) (hG0 : O.le K.zero G) (hU0 : O.le K.zero U)
    (hA2 : O.le K.zero A2) (ha : O.le K.zero a) (ham : O.le K.zero am) (ha2 : O.le K.zero a2) (ha2ne : a2 ≠ K.zero)
    (hn4 : O.le K.zero n4)
    (hU1 : O.le U K.one) (hq1 : O.le q4 K.one) (hVG1 : O.le (K.mul V G) K.one)
    (hkn : O.le (K.mul k n4) (K.mul k' n8))
    (hid : K.mul a (K.add (K.mul A2 a) n4) = K.mul a2 (K.add (K.mul A2 am) n8))
    (hV : O.le (K.mul (K.mul (K.mul k V) G) a2) (K.mul k' a)) :
    O.le (K.mul (K.mul k V) (K.add (K.mul (K.add (K.mul A2 a) n4) G) (K.neg (K.mul (K.mul A2 a) (K.mul G U)))))
      (K.mul k' (K.add (K.add (K.mul A2 am) n8) (K.neg (K.mul (K.mul A2 am) (K.mul q4 U))))) := by
  have u1 := AltSum.le_sub K O K.one U hU1
  have q1 := AltSum.le_sub K O K.one q4 hq1
  have kVG0 : O.le K.zero (K.mul (K.mul k V) G) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hk hV0) hG0
  -- R0 ≤ RHS
  have s1 : O.le (K.add (K.mul (K.mul k' (K.mul A2 am)) (K.add K.one (K.neg U))) (K.mul k' n8))
      (K.mul k' (K.add (K.add (K.mul A2 am) n8) (K.neg (K.mul (K.mul A2 am) (K.mul q4 U))))) := by
    apply le_of_sub K O
    have t := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ hk' (O.mul_nonneg _ _ hA2 ham)) hU0) q1
    refine O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_)
    lib_ring
  -- L ≤ R0
  have s2 : O.le (K.mul (K.mul k V) (K.add (K.mul (K.add (K.mul A2 a) n4) G) (K.neg (K.mul (K.mul A2 a) (K.mul G U)))))
      (K.add (K.mul (K.mul k' (K.mul A2 am)) (K.add K.one (K.neg U))) (K.mul k' n8)) := by
    cases O.le_total (K.mul (K.mul (K.mul k V) G) a) (K.mul k' am) with
    | inl h =>
      have t1 := N0CellC.mul_le_l K O _ _ (K.mul A2 (K.add K.one (K.neg U))) (O.mul_nonneg _ _ hA2 u1) h
      have t2 : O.le (K.mul (K.mul (K.mul k V) G) n4) (K.mul k' n8) := by
        have m := N0CellC.mul_le_l K O _ _ (K.mul k n4) (O.mul_nonneg _ _ hk hn4) hVG1
        refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m
          (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) hkn))
        · lib_ring
        · lib_ring
      have t := O.add_le_add _ _ _ _ t1 t2
      refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
      · lib_ring
      · lib_ring
    | inr h =>
      have w1 : O.le (K.mul (K.mul (K.mul k V) G) (K.add (K.mul A2 a) n4)) (K.mul k' (K.add (K.mul A2 am) n8)) := by
        apply O.pos_cancel _ _ a2 ha2 ha2ne
        have m := O.mul_le_mul_right _ _ (K.add (K.mul A2 a) n4) hV
          (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ hA2 ha) hn4)
        refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ m (N0Close.le_eq K O _ _ ?_))
        · lib_ring
        · rw [show K.mul (K.mul k' a) (K.add (K.mul A2 a) n4) = K.mul k' (K.mul a (K.add (K.mul A2 a) n4)) by lib_ring, hid]
          lib_ring
      have d1 := AltSum.le_sub K O _ _ w1
      have d2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA2 hU0) (AltSum.le_sub K O _ _ h)
      apply le_of_sub K O
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ d1 d2) (N0Close.le_eq K O _ _ ?_)
      lib_ring
  exact O.le_trans _ _ _ s2 s1

theorem nat_id (c w : Nat) :
    (2 * w + 4) * ((2 * w + 4 * c + 8) * (2 * w + 4) + (8 * c + 4))
      = (2 * w + 6) * ((2 * w + 4 * c + 8) * (2 * w + 2) + (8 * c + 8)) := by lib_nat

theorem nat_kn (c : Nat) : (2 * c + 4) * (8 * c + 4) ≤ (2 * c + 3) * (8 * c + 8) := by
  rw [show (2 * c + 3) * (8 * c + 8) = (2 * c + 4) * (8 * c + 4) + 8 by lib_nat]; exact Nat.le_add_right _ _

/-- **CI for every 0 ≤ Q ≤ 1** under (2c+4)Q^{4c+7}Q^{4w+10}(2w+6) ≤ (2c+3)(2w+4) -/
theorem CIg (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (c w : Nat)
    (hV : O.le (K.mul (K.mul (K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7))) (pwR K Q (4 * w + 10))) (cN K (2 * w + 6)))
      (K.mul (cN K (2 * c + 3)) (cN K (2 * w + 4)))) :
    O.le (K.mul (K.mul (cN K (2 * c + 4)) (pwR K Q (4 * c + 7))) (K.add (DiagStep.Dp K Q c w) (K.neg (DiagStep.Dm K Q c w))))
      (K.mul (cN K (2 * c + 3)) (K.add (DiagStep.Yp K c w) (K.neg (DiagStep.Ym K Q c w)))) := by
  have nn := fun j => SU2CharExp.cN_nn K O h1 j
  have pn := fun j => AreaLower.pw_nn K O Q hQ0 h1 j
  have p1 := fun j => Tail.pw_le_one K O h1 Q hQ0 hQ1 j
  have eDp : DiagStep.Dp K Q c w = K.mul (K.add (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 4))) (cN K (8 * c + 4)))
      (pwR K Q (4 * w + 10)) := by
    unfold DiagStep.Dp
    rw [DiagStep.cN_sum K ((2 * w + 4 * c + 8) * (2 * w + 4)) (8 * c + 4) ((2 * w + 4 * c + 6) * (2 * w + 6)) (by lib_nat),
      SU2CharExp.cN_mul K (2 * w + 4 * c + 8) (2 * w + 4)]
  have eDm : DiagStep.Dm K Q c w = K.mul (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 4)))
      (K.mul (pwR K Q (4 * w + 10)) (pwR K Q (8 * c + 4))) := by
    unfold DiagStep.Dm
    rw [SU2CharExp.cN_mul K (2 * w + 4 * c + 8) (2 * w + 4),
      DiagStep.pw_split K Q (4 * w + 10) (8 * c + 4) (4 * w + 8 * c + 14) (by lib_nat)]
  have eYp : DiagStep.Yp K c w = K.add (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 2))) (cN K (8 * c + 8)) := by
    unfold DiagStep.Yp
    rw [DiagStep.cN_sum K ((2 * w + 4 * c + 8) * (2 * w + 2)) (8 * c + 8) ((2 * w + 4 * c + 6) * (2 * w + 4)) (by lib_nat),
      SU2CharExp.cN_mul K (2 * w + 4 * c + 8) (2 * w + 2)]
  have eYm : DiagStep.Ym K Q c w = K.mul (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 2)))
      (K.mul (pwR K Q 4) (pwR K Q (8 * c + 4))) := by
    unfold DiagStep.Ym
    rw [SU2CharExp.cN_mul K (2 * w + 4 * c + 8) (2 * w + 2), DiagStep.pw_split K Q 4 (8 * c + 4) (8 * c + 8) (by lib_nat)]
  have hid : K.mul (cN K (2 * w + 4)) (K.add (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 4))) (cN K (8 * c + 4)))
      = K.mul (cN K (2 * w + 6)) (K.add (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 2))) (cN K (8 * c + 8))) := by
    have l : K.mul (cN K (2 * w + 4)) (K.add (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 4))) (cN K (8 * c + 4)))
        = cN K ((2 * w + 4) * ((2 * w + 4 * c + 8) * (2 * w + 4) + (8 * c + 4))) := by
      rw [SU2CharExp.cN_mul K (2 * w + 4), DiagStep.cN_sum K ((2 * w + 4 * c + 8) * (2 * w + 4)) (8 * c + 4) _ rfl,
        SU2CharExp.cN_mul K (2 * w + 4 * c + 8)]
    have r : K.mul (cN K (2 * w + 6)) (K.add (K.mul (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 2))) (cN K (8 * c + 8)))
        = cN K ((2 * w + 6) * ((2 * w + 4 * c + 8) * (2 * w + 2) + (8 * c + 8))) := by
      rw [SU2CharExp.cN_mul K (2 * w + 6), DiagStep.cN_sum K ((2 * w + 4 * c + 8) * (2 * w + 2)) (8 * c + 8) _ rfl,
        SU2CharExp.cN_mul K (2 * w + 4 * c + 8)]
    rw [l, r, nat_id c w]
  have hkn : O.le (K.mul (cN K (2 * c + 4)) (cN K (8 * c + 4))) (K.mul (cN K (2 * c + 3)) (cN K (8 * c + 8))) := by
    rw [← SU2CharExp.cN_mul K (2 * c + 4) (8 * c + 4), ← SU2CharExp.cN_mul K (2 * c + 3) (8 * c + 8)]
    exact SU2CharExp.cN_mono K O h1 _ _ (nat_kn c)
  have hVG1 : O.le (K.mul (pwR K Q (4 * c + 7)) (pwR K Q (4 * w + 10))) K.one :=
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (p1 (4 * c + 7)) (pn _))
      (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (K.one_mul _)) (p1 _))
  have a2ne : cN K (2 * w + 6) ≠ K.zero := GridQ.cN_pos K O h1 h10 (2 * w + 5)
  rw [eDp, eDm, eYp, eYm]
  exact ci_alg K O (cN K (2 * c + 4)) (cN K (2 * c + 3)) (pwR K Q (4 * c + 7)) (pwR K Q (4 * w + 10)) (pwR K Q (8 * c + 4))
    (pwR K Q 4) (cN K (2 * w + 4 * c + 8)) (cN K (2 * w + 4)) (cN K (2 * w + 2)) (cN K (2 * w + 6)) (cN K (8 * c + 4))
    (cN K (8 * c + 8)) (nn _) (nn _) (pn _) (pn _) (pn _) (nn _) (nn _) (nn _) (nn _) a2ne (nn _)
    (p1 _) (p1 _) hVG1 hkn hid hV

end DiagCIg

#print axioms DiagCIg.le_of_sub
#print axioms DiagCIg.ci_alg
#print axioms DiagCIg.nat_id
#print axioms DiagCIg.nat_kn
#print axioms DiagCIg.CIg

/-
  ym/HeatGood — T45, G60 piece (a0): a truncated heat list is v-good (L1Full.Good) at small coupling:
  for 0 ≤ q ≤ 1, q ≠ 0, 2q² ≤ 1 and every truncation L, the list (j+1) q^{j(j+2)} (j < L) satisfies
  positivity, the v-monotonicity VV at every m (including the truncation edge), and the base condition.
  The edge needs Y_m Y_{m+2} + Y_{m+2}² ≤ Y_{m+1}², i.e. (m+1)(m+3)Q + (m+3)² Q^{2m+5} ≤ (m+2)² (Q = q²),
  which follows from (m+3)² Q^{2m+5} ≤ 1 (induction: 9Q⁵ ≤ 1, 16Q² ≤ 9). Lean 4 core only, no axioms.
-/
import ym.HalfRatio
import ym.L1Full
import ym.HeatLR
import ym.HeatUpperLR2

namespace HeatGood

open YMChain LinkIntegral SU2Char QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nsq (m : Nat) : 16 * ((m + 3) * (m + 3)) = 9 * ((m + 4) * (m + 4)) + (7 * m * m + 24 * m) := by lib_nat

/-- (m+3)² Q^{2m+5} ≤ 1 -/
theorem tm (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h9 : O.le (K.mul (cN K 9) (pwR K Q 5)) K.one) (h16 : O.le (K.mul (cN K 16) (K.mul Q Q)) (cN K 9)) :
    ∀ m, O.le (K.mul (cN K ((m + 3) * (m + 3))) (pwR K Q (2 * m + 5))) K.one
  | 0 => h9
  | m + 1 => by
    have ih := tm h1 h10 Q hQ0 h9 h16 m
    have nn := fun k => SU2CharExp.cN_nn K O h1 k
    have P0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * m + 5)
    -- 9 (m+4)² ≤ 16 (m+3)²
    have nm : 9 * ((m + 4) * (m + 4)) ≤ 16 * ((m + 3) * (m + 3)) := by rw [nsq]; exact Nat.le_add_right _ _
    have c := SU2CharExp.cN_mono K O h1 _ _ nm
    rw [SU2CharExp.cN_mul K 9 ((m + 4) * (m + 4)), SU2CharExp.cN_mul K 16 ((m + 3) * (m + 3))] at c
    have QQ0 := O.mul_nonneg _ _ hQ0 hQ0
    have a := O.mul_le_mul_right _ _ (K.mul (pwR K Q (2 * m + 5)) (K.mul Q Q)) c (O.mul_nonneg _ _ P0 QQ0)
    -- 16 (m+3)² P Q² = ((m+3)² P)(16 Q²) ≤ 1 · 9
    have b := O.mul_le_mul_right _ _ (K.mul (cN K 16) (K.mul Q Q)) ih (O.mul_nonneg _ _ (nn 16) QQ0)
    rw [K.one_mul] at b
    have b2 := O.le_trans _ _ _ b h16
    rw [show K.mul (K.mul (cN K ((m + 3) * (m + 3))) (pwR K Q (2 * m + 5))) (K.mul (cN K 16) (K.mul Q Q))
      = K.mul (K.mul (cN K 16) (cN K ((m + 3) * (m + 3)))) (K.mul (pwR K Q (2 * m + 5)) (K.mul Q Q)) by lib_ring] at b2
    have d := O.le_trans _ _ _ a b2
    have e : pwR K Q (2 * (m + 1) + 5) = K.mul (pwR K Q (2 * m + 5)) (K.mul Q Q) := by
      show K.mul (K.mul (pwR K Q (2 * m + 5)) Q) Q = _; lib_ring
    rw [show m + 1 + 3 = m + 4 from rfl, e]
    apply O.pos_cancel _ _ (cN K 9) (nn 9) (GridQ.cN_pos K O h1 h10 8)
    rw [show K.mul (K.mul (cN K ((m + 4) * (m + 4))) (K.mul (pwR K Q (2 * m + 5)) (K.mul Q Q))) (cN K 9)
      = K.mul (K.mul (cN K 9) (cN K ((m + 4) * (m + 4)))) (K.mul (pwR K Q (2 * m + 5)) (K.mul Q Q)) by lib_ring,
      K.one_mul]
    exact d

/-- edge inequality in Q-units: (m+1)(m+3) Q + (m+3)² Q^{2m+5} ≤ (m+2)² -/
theorem edge_inner (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (h9 : O.le (K.mul (cN K 9) (pwR K Q 5)) K.one) (h16 : O.le (K.mul (cN K 16) (K.mul Q Q)) (cN K 9)) (m : Nat) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3))) Q) (K.mul (cN K ((m + 3) * (m + 3))) (pwR K Q (2 * m + 5))))
      (cN K ((m + 2) * (m + 2))) := by
  have a := O.mul_le_mul_right _ _ (cN K ((m + 1) * (m + 3))) hQ1 (SU2CharExp.cN_nn K O h1 _)
  rw [K.one_mul, K.mul_comm] at a
  have s := O.add_le_add _ _ _ _ a (tm K O h1 h10 Q hQ0 h9 h16 m)
  rw [HeatV.nC m, cN_add K ((m + 1) * (m + 3)) 1]
  have c1 : cN K 1 = K.one := by unfold cN; lib_ring
  rw [c1]; exact s

/-- edge inequality for the heat sequence: (Y_m + Y_{m+2}) Y_{m+2} ≤ Y_{m+1} Y_{m+1} -/
theorem heat_edge (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hQ1 : O.le (pwR K q 2) K.one)
    (h9 : O.le (K.mul (cN K 9) (pwR K (pwR K q 2) 5)) K.one)
    (h16 : O.le (K.mul (cN K 16) (K.mul (pwR K q 2) (pwR K q 2))) (cN K 9)) (m : Nat) :
    O.le (K.mul (K.add (HalfRatio.Yh K q m) (HalfRatio.Yh K q (m + 2))) (HalfRatio.Yh K q (m + 2)))
      (K.mul (HalfRatio.Yh K q (m + 1)) (HalfRatio.Yh K q (m + 1))) := by
  unfold HalfRatio.Yh
  have hQ0 : O.le K.zero (pwR K q 2) := AreaLower.pw_nn K O q hq0 h1 2
  have I := edge_inner K O h1 h10 (pwR K q 2) hQ0 hQ1 h9 h16 m
  have s := O.mul_le_mul_right _ _ _ I (AreaLower.pw_nn K O q hq0 h1 (2 * ((m + 1) * (m + 3))))
  have p1 := HalfRatio.pq K q (2 * ((m + 1) * (m + 3))) _ _ 1 (HalfRatio.ex1 m)
  have p2 := HalfRatio.pq K q (2 * ((m + 1) * (m + 3))) _ _ (2 * m + 5) (HalfRatio.ex2 m)
  have p3 := HalfRatio.pq K q (2 * ((m + 1) * (m + 3))) _ _ 0 (HalfRatio.ex3 m)
  rw [show m + 2 + 1 = m + 3 from rfl, show m + 2 + 2 = m + 4 from rfl, show m + 1 + 1 = m + 2 from rfl,
    show m + 1 + 2 = m + 3 from rfl]
  have c1 := SU2CharExp.cN_mul K (m + 1) (m + 3)
  have c2 := SU2CharExp.cN_mul K (m + 3) (m + 3)
  have c3 := SU2CharExp.cN_mul K (m + 2) (m + 2)
  have z0 : pwR K (pwR K q 2) 0 = K.one := rfl
  have z1 : pwR K (pwR K q 2) 1 = pwR K q 2 := by show K.mul K.one (pwR K q 2) = _; lib_ring
  rw [z0] at p3; rw [z1] at p1
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_))
  · rw [c1, c2]
    have e : K.mul (K.add (K.mul (cN K (m + 1)) (pwR K q (m * (m + 2)))) (K.mul (cN K (m + 3)) (pwR K q ((m + 2) * (m + 4)))))
        (K.mul (cN K (m + 3)) (pwR K q ((m + 2) * (m + 4)))) =
        K.add (K.mul (K.mul (cN K (m + 1)) (cN K (m + 3))) (K.mul (pwR K q (m * (m + 2))) (pwR K q ((m + 2) * (m + 4)))))
          (K.mul (K.mul (cN K (m + 3)) (cN K (m + 3))) (K.mul (pwR K q ((m + 2) * (m + 4))) (pwR K q ((m + 2) * (m + 4))))) := by lib_ring
    rw [e, p1, p2]; lib_ring
  · rw [c3]
    have e : K.mul (K.mul (cN K (m + 2)) (pwR K q ((m + 1) * (m + 3)))) (K.mul (cN K (m + 2)) (pwR K q ((m + 1) * (m + 3)))) =
        K.mul (K.mul (cN K (m + 2)) (cN K (m + 2))) (K.mul (pwR K q ((m + 1) * (m + 3))) (pwR K q ((m + 1) * (m + 3)))) := by lib_ring
    rw [e, p3]; lib_ring

theorem coY (q : R) (L j : Nat) (h : j < L) : co K (HeatDec.heat K q 0 L) j = HalfRatio.Yh K q j := by
  rw [SecondRing.co_heat K q L 0 j h, Nat.zero_add]; rfl

theorem Yh_nn (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (j : Nat) : O.le K.zero (HalfRatio.Yh K q j) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O q hq0 h1 _)

theorem co_nn (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (L j : Nat) :
    O.le K.zero (co K (HeatDec.heat K q 0 L) j) := by
  cases Nat.lt_or_ge j L with
  | inl h => rw [coY K q L j h]; exact Yh_nn K O h1 q hq0 j
  | inr h => rw [HeatLR.co_out K _ j (by rw [SecondRing.len_heat]; exact h)]; exact O.le_refl _

theorem co_zero (q : R) (L j : Nat) (h : L ≤ j) : co K (HeatDec.heat K q 0 L) j = K.zero :=
  HeatLR.co_out K _ j (by rw [SecondRing.len_heat]; exact h)

theorem pw_ne (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hqne : q ≠ K.zero) (h10 : K.one ≠ K.zero) :
    ∀ k, pwR K q k ≠ K.zero
  | 0 => h10
  | k + 1 => fun e => hqne (O.pos_mul_eq_zero _ _ (AreaLower.pw_nn K O q hq0 h1 k) (pw_ne h1 q hq0 hqne h10 k) e)

/-- **heat list is v-good** at small coupling -/
theorem heat_good (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one)
    (hqne : q ≠ K.zero) (h2 : O.le (K.mul (cN K 2) (pwR K q 2)) K.one) (L : Nat) :
    L1Full.Good K O (HeatDec.heat K q 0 L) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have Q0 : O.le K.zero (pwR K q 2) := AreaLower.pw_nn K O q hq0 h1 2
  have QQ0 := O.mul_nonneg _ _ Q0 Q0
  -- Q ≤ 1
  have hQ1 : O.le (pwR K q 2) K.one := by
    have a := O.mul_le_mul_right _ _ (pwR K q 2) (SU2CharExp.cN_mono K O h1 1 2 (by decide)) Q0
    rw [show K.mul (cN K 1) (pwR K q 2) = pwR K q 2 by unfold cN; lib_ring] at a
    exact O.le_trans _ _ _ a h2
  -- 4Q² ≤ 1
  have s2 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 2) Q0) h2
  rw [show K.mul (K.mul (cN K 2) (pwR K q 2)) (K.mul (cN K 2) (pwR K q 2)) = K.mul (cN K 4) (K.mul (pwR K q 2) (pwR K q 2)) by
    unfold cN; lib_ring, K.one_mul] at s2
  have h16 : O.le (K.mul (cN K 16) (K.mul (pwR K q 2) (pwR K q 2))) (cN K 9) := by
    have a := HeatUpperLR.mul_le_l K O (cN K 4) _ _ (nn 4) s2
    rw [show K.mul (cN K 4) (K.mul (cN K 4) (K.mul (pwR K q 2) (pwR K q 2))) = K.mul (cN K 16) (K.mul (pwR K q 2) (pwR K q 2)) by
      unfold cN; lib_ring, show K.mul (cN K 4) K.one = cN K 4 by lib_ring] at a
    exact O.le_trans _ _ _ a (SU2CharExp.cN_mono K O h1 4 9 (by decide))
  -- 32 Q⁵ ≤ 1, hence 9 Q⁵ ≤ 1
  have s4 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 4) QQ0) s2
  rw [K.one_mul] at s4
  have s5 := O.mul_le_mul_right _ _ _ s4 (O.mul_nonneg _ _ (nn 2) Q0)
  rw [K.one_mul] at s5
  have s6 := O.le_trans _ _ _ s5 h2
  have h9 : O.le (K.mul (cN K 9) (pwR K (pwR K q 2) 5)) K.one := by
    have e : K.mul (K.mul (K.mul (cN K 4) (K.mul (pwR K q 2) (pwR K q 2))) (K.mul (cN K 4) (K.mul (pwR K q 2) (pwR K q 2))))
        (K.mul (cN K 2) (pwR K q 2)) = K.mul (cN K 32) (pwR K (pwR K q 2) 5) := by
      show _ = K.mul (cN K 32) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (pwR K q 2)) (pwR K q 2)) (pwR K q 2)) (pwR K q 2)) (pwR K q 2))
      unfold cN; lib_ring
    rw [e] at s6
    exact O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 9 32 (by decide))
      (AreaLower.pw_nn K O _ Q0 h1 5)) s6
  have Ynn := Yh_nn K O h1 q hq0
  have cnn := co_nn K O h1 q hq0 L
  refine ⟨cnn, fun j hj => ?_, fun m => ?_, ?_⟩
  · -- nonzero entries
    rw [SecondRing.len_heat] at hj
    rw [coY K q L j hj]
    unfold HalfRatio.Yh
    intro e
    exact pw_ne K O h1 q hq0 hqne h10 _ (O.pos_mul_eq_zero _ _ (nn _) (GridQ.cN_pos K O h1 h10 j) e)
  · -- VV at m
    unfold HalfRatio.VV
    cases Nat.lt_or_ge (m + 3) L with
    | inl h =>
      rw [coY K q L m (Nat.lt_of_le_of_lt (Nat.le_add_right m 3) h),
        coY K q L (m + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right (m + 1) 2) h),
        coY K q L (m + 2) (Nat.lt_of_le_of_lt (Nat.le_add_right (m + 2) 1) h), coY K q L (m + 3) h]
      exact HalfRatio.heat_VV K O h1 q hq0 hQ1 m
    | inr h =>
      cases Nat.lt_or_ge (m + 2) L with
      | inl h' =>
        rw [coY K q L m (Nat.lt_of_le_of_lt (Nat.le_add_right m 2) h'),
          coY K q L (m + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right (m + 1) 1) h'),
          coY K q L (m + 2) h', co_zero K q L (m + 3) h,
          show K.add (HalfRatio.Yh K q (m + 1)) K.zero = HalfRatio.Yh K q (m + 1) by lib_ring]
        exact heat_edge K O h1 h10 q hq0 hQ1 h9 h16 m
      | inr h' =>
        rw [co_zero K q L (m + 2) h', show K.mul (K.add (co K (HeatDec.heat K q 0 L) m) K.zero) K.zero = K.zero by lib_ring]
        exact O.mul_nonneg _ _ (by
          have := O.add_le_add _ _ _ _ (cnn (m + 1)) (cnn (m + 3))
          rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this) (cnn (m + 1))
  · -- base: X₁² ≤ (X₀ + X₂) X₀, from X₁ ≤ X₀
    have x1 : O.le (co K (HeatDec.heat K q 0 L) 1) (co K (HeatDec.heat K q 0 L) 0) := by
      cases Nat.lt_or_ge 1 L with
      | inl h =>
        rw [coY K q L 1 h, coY K q L 0 (Nat.lt_of_le_of_lt (Nat.zero_le 1) h)]
        -- 2 q³ ≤ 2 q² ≤ 1 = Y₀
        unfold HalfRatio.Yh
        have a := O.mul_le_mul_right _ _ (pwR K q 2) hq1 Q0
        rw [K.one_mul] at a
        have b := HeatUpperLR.mul_le_l K O (cN K 2) _ _ (nn 2) a
        rw [show K.mul (cN K 2) (K.mul q (pwR K q 2)) = K.mul (cN K (1 + 1)) (pwR K q (1 * (1 + 2))) by
          show K.mul (cN K 2) (K.mul q (K.mul (K.mul K.one q) q)) = K.mul (cN K 2) (K.mul (K.mul (K.mul K.one q) q) q); lib_ring] at b
        refine O.le_trans _ _ _ b (O.le_trans _ _ _ h2 (TripleE.le_of_eq' K O _ _ ?_))
        show K.one = K.mul (cN K 1) K.one; unfold cN; lib_ring
      | inr h => rw [co_zero K q L 1 h]; exact cnn 0
    have a := SecondRingAlg.sq_mono K O _ _ (cnn 1) x1
    refine O.le_trans _ _ _ a (O.mul_le_mul_right _ _ _ (HeatUpperLR2.le_add_r K O _ _ (cnn 2)) (cnn 0))

end HeatGood

#print axioms HeatGood.nsq
#print axioms HeatGood.tm
#print axioms HeatGood.edge_inner
#print axioms HeatGood.heat_edge
#print axioms HeatGood.coY
#print axioms HeatGood.Yh_nn
#print axioms HeatGood.co_nn
#print axioms HeatGood.co_zero
#print axioms HeatGood.pw_ne
#print axioms HeatGood.heat_good

/-
  ym/HeatGoodL — T45, G56a: the truncated heat list (j+1) q^{j(j+2)} (j < L) is v-good (L1Full.Good) for every
  0 < q with Q = q² ≤ 1, as soon as the truncation is long enough that the single edge condition holds.
  The interior VV holds for every Q ≤ 1 (HalfRatio.heat_VV), the base X₁² ≤ (X₀ + X₂)X₀ is
  1 + 3x⁴ − 4x³ = (1 − x)²(3x² + 2x + 1) ≥ 0 (x = q²), and the edge at m = L − 3 follows from
  (m+3)² Q^{2m+5} ≤ 1, which propagates from one base index m₀ under (m₀+4)² Q² ≤ (m₀+3)².
  Lean 4 core only, no axioms.
-/
import ym.HeatGood
import ym.DiagStep
import ym.AltSum
import ym.N0Close
import ym.HeatV

namespace HeatGoodL

open YMChain LinkIntegral SU2Char QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem nat_ratio (m0 d : Nat) : (m0 + d + 4) * (m0 + 3) + d = (m0 + d + 3) * (m0 + 4) := by lib_nat

theorem nat_ratio_sq (m0 d : Nat) :
    (m0 + 3) * (m0 + 3) * ((m0 + d + 4) * (m0 + d + 4)) ≤ (m0 + 4) * (m0 + 4) * ((m0 + d + 3) * (m0 + d + 3)) := by
  have a : (m0 + d + 4) * (m0 + 3) ≤ (m0 + d + 3) * (m0 + 4) := by
    rw [← nat_ratio m0 d]; exact Nat.le_add_right _ _
  have b := Nat.mul_le_mul a a
  have e1 : (m0 + 3) * (m0 + 3) * ((m0 + d + 4) * (m0 + d + 4))
      = (m0 + d + 4) * (m0 + 3) * ((m0 + d + 4) * (m0 + 3)) := by lib_nat
  have e2 : (m0 + 4) * (m0 + 4) * ((m0 + d + 3) * (m0 + d + 3))
      = (m0 + d + 3) * (m0 + 4) * ((m0 + d + 3) * (m0 + 4)) := by lib_nat
  rw [e1, e2]; exact b

theorem cN_sq_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (m : Nat) : cN K ((m + 3) * (m + 3)) ≠ K.zero := by
  have e : (m + 3) * (m + 3) = (m + 3) * (m + 2) + m + 2 + 1 := by lib_nat
  rw [e]; exact GridQ.cN_pos K O h1 h10 _

/-- (m+3)² Q^{2m+5} ≤ 1 for every m ≥ m₀, from the base m₀ and the ratio bound at m₀ -/
theorem tmG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (m0 : Nat)
    (hb : O.le (K.mul (cN K ((m0 + 3) * (m0 + 3))) (pwR K Q (2 * m0 + 5))) K.one)
    (hr : O.le (K.mul (cN K ((m0 + 4) * (m0 + 4))) (K.mul Q Q)) (cN K ((m0 + 3) * (m0 + 3)))) :
    ∀ d, O.le (K.mul (cN K ((m0 + d + 3) * (m0 + d + 3))) (pwR K Q (2 * (m0 + d) + 5))) K.one
  | 0 => hb
  | d + 1 => by
    have ih := tmG h1 h10 Q hQ0 m0 hb hr d
    have nn := fun k => SU2CharExp.cN_nn K O h1 k
    have P0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * (m0 + d) + 5)
    have QQ0 := O.mul_nonneg _ _ hQ0 hQ0
    have c := SU2CharExp.cN_mono K O h1 _ _ (nat_ratio_sq m0 d)
    rw [SU2CharExp.cN_mul K ((m0 + 3) * (m0 + 3)) ((m0 + d + 4) * (m0 + d + 4)),
      SU2CharExp.cN_mul K ((m0 + 4) * (m0 + 4)) ((m0 + d + 3) * (m0 + d + 3))] at c
    have a := O.mul_le_mul_right _ _ (K.mul (pwR K Q (2 * (m0 + d) + 5)) (K.mul Q Q)) c (O.mul_nonneg _ _ P0 QQ0)
    have b := O.mul_le_mul_right _ _ (K.mul (cN K ((m0 + 4) * (m0 + 4))) (K.mul Q Q)) ih (O.mul_nonneg _ _ (nn _) QQ0)
    rw [K.one_mul] at b
    have b2 := O.le_trans _ _ _ b hr
    have d2 : O.le (K.mul (K.mul (cN K ((m0 + 3) * (m0 + 3))) (cN K ((m0 + d + 4) * (m0 + d + 4))))
        (K.mul (pwR K Q (2 * (m0 + d) + 5)) (K.mul Q Q))) (cN K ((m0 + 3) * (m0 + 3))) := by
      refine O.le_trans _ _ _ a (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) b2)
      generalize cN K ((m0 + 4) * (m0 + 4)) = u; generalize cN K ((m0 + d + 3) * (m0 + d + 3)) = v
      generalize pwR K Q (2 * (m0 + d) + 5) = p; lib_ring
    have e : pwR K Q (2 * (m0 + (d + 1)) + 5) = K.mul (pwR K Q (2 * (m0 + d) + 5)) (K.mul Q Q) := by
      rw [DiagStep.pw_split K Q (2 * (m0 + d) + 5) 2 _ (by lib_nat)]
      show K.mul (pwR K Q (2 * (m0 + d) + 5)) (K.mul (K.mul K.one Q) Q) = _
      lib_ring
    rw [e, show m0 + (d + 1) + 3 = m0 + d + 4 by lib_nat]
    apply O.pos_cancel _ _ (cN K ((m0 + 3) * (m0 + 3))) (nn _) (cN_sq_ne K O h1 h10 m0)
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ d2 (N0Close.le_eq K O _ _ ?_))
    · generalize cN K ((m0 + 3) * (m0 + 3)) = u; generalize cN K ((m0 + d + 4) * (m0 + d + 4)) = v
      generalize pwR K Q (2 * (m0 + d) + 5) = p; lib_ring
    · generalize cN K ((m0 + 3) * (m0 + 3)) = u; lib_ring

/-- edge inequality in Q-units from the single bound (m+3)² Q^{2m+5} ≤ 1 -/
theorem edge_innerT (h1 : O.le K.zero K.one) (Q : R) (hQ1 : O.le Q K.one) (m : Nat)
    (t : O.le (K.mul (cN K ((m + 3) * (m + 3))) (pwR K Q (2 * m + 5))) K.one) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3))) Q) (K.mul (cN K ((m + 3) * (m + 3))) (pwR K Q (2 * m + 5))))
      (cN K ((m + 2) * (m + 2))) := by
  have a := O.mul_le_mul_right _ _ (cN K ((m + 1) * (m + 3))) hQ1 (SU2CharExp.cN_nn K O h1 _)
  rw [K.one_mul, K.mul_comm] at a
  have s := O.add_le_add _ _ _ _ a t
  rw [HeatV.nC m, cN_add K ((m + 1) * (m + 3)) 1]
  have c1 : cN K 1 = K.one := by unfold cN; lib_ring
  rw [c1]; exact s

/-- edge inequality for the heat sequence at index m -/
theorem heat_edgeT (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hQ1 : O.le (pwR K q 2) K.one) (m : Nat)
    (t : O.le (K.mul (cN K ((m + 3) * (m + 3))) (pwR K (pwR K q 2) (2 * m + 5))) K.one) :
    O.le (K.mul (K.add (HalfRatio.Yh K q m) (HalfRatio.Yh K q (m + 2))) (HalfRatio.Yh K q (m + 2)))
      (K.mul (HalfRatio.Yh K q (m + 1)) (HalfRatio.Yh K q (m + 1))) := by
  unfold HalfRatio.Yh
  have I := edge_innerT K O h1 (pwR K q 2) hQ1 m t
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

theorem add_nn (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) := by
  have s := O.add_le_add _ _ _ _ ha hb
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at s; exact s

/-- 4x³ ≤ 1 + 3x⁴ for 0 ≤ x ≤ 1: the difference is (1 − x)²(3x² + 2x + 1) -/
theorem base_poly (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) :
    O.le (K.mul (cN K 4) (K.mul x (K.mul x x))) (K.add K.one (K.mul (cN K 3) (K.mul (K.mul x x) (K.mul x x)))) := by
  have u := AltSum.le_sub K O K.one x hx1
  have p : O.le K.zero (K.add (K.add (K.mul (cN K 3) (K.mul x x)) (K.mul (cN K 2) x)) K.one) :=
    add_nn K O _ _ (add_nn K O _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 3) (O.mul_nonneg _ _ hx0 hx0))
      (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) hx0)) h1
  have D := O.mul_nonneg _ _ (O.mul_nonneg _ _ u u) p
  have s := O.add_le_add _ _ _ _ (O.le_refl (K.mul (cN K 4) (K.mul x (K.mul x x)))) D
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · lib_ring
  · have c2 : cN K 2 = K.add K.one K.one := by unfold cN; lib_ring
    have c3 : cN K 3 = K.add K.one (K.add K.one K.one) := by unfold cN; lib_ring
    have c4 : cN K 4 = K.add K.one (K.add K.one (K.add K.one K.one)) := by unfold cN; lib_ring
    rw [c2, c3, c4]; lib_ring

/-- **long heat list is v-good**: only the edge bound at the last index is needed -/
theorem heat_goodL (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hQ1 : O.le (pwR K q 2) K.one) (hqne : q ≠ K.zero) (m : Nat)
    (t : O.le (K.mul (cN K ((m + 3) * (m + 3))) (pwR K (pwR K q 2) (2 * m + 5))) K.one) :
    L1Full.Good K O (HeatDec.heat K q 0 (m + 3)) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have cnn := HeatGood.co_nn K O h1 q hq0 (m + 3)
  have Q0 : O.le K.zero (pwR K q 2) := AreaLower.pw_nn K O q hq0 h1 2
  refine ⟨cnn, fun j hj => ?_, fun m' => ?_, ?_⟩
  · rw [SecondRing.len_heat] at hj
    rw [HeatGood.coY K q (m + 3) j hj]
    unfold HalfRatio.Yh
    intro e
    exact HeatGood.pw_ne K O h1 q hq0 hqne h10 _ (O.pos_mul_eq_zero _ _ (nn _) (GridQ.cN_pos K O h1 h10 j) e)
  · unfold HalfRatio.VV
    cases Nat.lt_or_ge (m' + 3) (m + 3) with
    | inl h =>
      rw [HeatGood.coY K q (m + 3) m' (Nat.lt_of_le_of_lt (Nat.le_add_right m' 3) h),
        HeatGood.coY K q (m + 3) (m' + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right (m' + 1) 2) h),
        HeatGood.coY K q (m + 3) (m' + 2) (Nat.lt_of_le_of_lt (Nat.le_add_right (m' + 2) 1) h),
        HeatGood.coY K q (m + 3) (m' + 3) h]
      exact HalfRatio.heat_VV K O h1 q hq0 hQ1 m'
    | inr h =>
      cases Nat.lt_or_ge (m' + 2) (m + 3) with
      | inl h' =>
        have em : m' = m := Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.le_antisymm h' h)))
        subst em
        rw [HeatGood.coY K q (m' + 3) m' (Nat.lt_of_le_of_lt (Nat.le_add_right m' 2) h'),
          HeatGood.coY K q (m' + 3) (m' + 1) (Nat.lt_of_le_of_lt (Nat.le_add_right (m' + 1) 1) h'),
          HeatGood.coY K q (m' + 3) (m' + 2) h', HeatGood.co_zero K q (m' + 3) (m' + 3) h,
          show K.add (HalfRatio.Yh K q (m' + 1)) K.zero = HalfRatio.Yh K q (m' + 1) by lib_ring]
        exact heat_edgeT K O h1 q hq0 hQ1 m' t
      | inr h' =>
        rw [HeatGood.co_zero K q (m + 3) (m' + 2) h',
          show K.mul (K.add (co K (HeatDec.heat K q 0 (m + 3)) m') K.zero) K.zero = K.zero by lib_ring]
        exact O.mul_nonneg _ _ (add_nn K O _ _ (cnn (m' + 1)) (cnn (m' + 3))) (cnn (m' + 1))
  · -- base: Y₁² ≤ (Y₀ + Y₂) Y₀, i.e. 4x³ ≤ 1 + 3x⁴ with x = q²
    rw [HeatGood.coY K q (m + 3) 0 (Nat.lt_of_le_of_lt (Nat.zero_le 2) (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2)
        (Nat.le_add_left 3 m))),
      HeatGood.coY K q (m + 3) 1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_succ 2))
        (Nat.le_add_left 3 m)),
      HeatGood.coY K q (m + 3) 2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 m))]
    show O.le (K.mul (K.mul (cN K 2) (pwR K q 3)) (K.mul (cN K 2) (pwR K q 3)))
      (K.mul (K.add (K.mul (cN K 1) (pwR K q 0)) (K.mul (cN K 3) (pwR K q 8))) (K.mul (cN K 1) (pwR K q 0)))
    have p33 : K.mul (pwR K q 3) (pwR K q 3) = pwR K q 6 := (DiagStep.pw_split K q 3 3 6 rfl).symm
    have p6 : pwR K q 6 = K.mul (pwR K q 2) (K.mul (pwR K q 2) (pwR K q 2)) := by
      rw [DiagStep.pw_split K q 2 4 6 rfl, DiagStep.pw_split K q 2 2 4 rfl]
    have p8 : pwR K q 8 = K.mul (K.mul (pwR K q 2) (pwR K q 2)) (K.mul (pwR K q 2) (pwR K q 2)) := by
      rw [DiagStep.pw_split K q 4 4 8 rfl, DiagStep.pw_split K q 2 2 4 rfl]
    have c1 : cN K 1 = K.one := by unfold cN; lib_ring
    have c4 : cN K 4 = K.mul (cN K 2) (cN K 2) := SU2CharExp.cN_mul K 2 2
    have B := base_poly K O h1 (pwR K q 2) Q0 hQ1
    rw [c4, ← p6, ← p33] at B
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ B (N0Close.le_eq K O _ _ ?_))
    · generalize cN K 2 = a; generalize pwR K q 3 = b; lib_ring
    · rw [p8, c1, show pwR K q 0 = K.one from rfl]
      generalize cN K 3 = a; generalize pwR K q 2 = b; lib_ring

/-- the edge bound and v-goodness at every length m₀ + d + 3 from one base index -/
theorem heat_goodG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (q : R) (hq0 : O.le K.zero q)
    (hQ1 : O.le (pwR K q 2) K.one) (hqne : q ≠ K.zero) (m0 : Nat)
    (hb : O.le (K.mul (cN K ((m0 + 3) * (m0 + 3))) (pwR K (pwR K q 2) (2 * m0 + 5))) K.one)
    (hr : O.le (K.mul (cN K ((m0 + 4) * (m0 + 4))) (K.mul (pwR K q 2) (pwR K q 2))) (cN K ((m0 + 3) * (m0 + 3))))
    (d : Nat) : L1Full.Good K O (HeatDec.heat K q 0 (m0 + d + 3)) :=
  heat_goodL K O h1 h10 q hq0 hQ1 hqne (m0 + d)
    (tmG K O h1 h10 (pwR K q 2) (AreaLower.pw_nn K O q hq0 h1 2) m0 hb hr d)

end HeatGoodL

#print axioms HeatGoodL.nat_ratio
#print axioms HeatGoodL.nat_ratio_sq
#print axioms HeatGoodL.cN_sq_ne
#print axioms HeatGoodL.tmG
#print axioms HeatGoodL.edge_innerT
#print axioms HeatGoodL.heat_edgeT
#print axioms HeatGoodL.add_nn
#print axioms HeatGoodL.base_poly
#print axioms HeatGoodL.heat_goodL
#print axioms HeatGoodL.heat_goodG

/-
  hodge/OctLoHit.lean — HODGE goal HC-T1c-e5 (onto, lower half assembled): every Gaussian rational w with
  |w₁| + |w₂| ≤ 1 (the four sign bounds ±w₁ ± w₂ ≤ 1) is hit exactly by a lower simplex (south pole 5) of the
  octahedral triangulation: ∃ s ∈ octK, t ∈ Δ², σ_s(t) = loL w (|w₁| + |w₂|), the lower-chart point
  [2m·conj(w) : 2|w|² + 2 − 2m] with m = |w|₁. The quadrant and t are those of hodge/OctUpHit, and the height is
  hodge/OctOnto5.m1_eq … m4_eq read through |·| (QAbs: |x| = x for x ≥ 0, |x| = −x for x < 0).
    abs_pos, abs_neg    |x| on the two sign cases
    map1 … map4        σ on the lower simplices is loL (q(t), m(t))
    lo_hit             the exact hit
  Lean 4 core plus hodge/OctOnto5, hodge/OctUpHit, hodge/BleOf, hodge/QAbs. Proofs by hand.
-/
import hodge.OctOnto5
import hodge.OctUpHit
import hodge.BleOf
import hodge.QAbs

namespace OctLoHit
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW OctOnto1 OctOnto5 QBle OctUpHit

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem abs_pos (x : Q) (h : ratPos.nn x) : absQ x = x := by
  cases x with
  | mk num den dp red =>
    cases num with
    | ofNat n => rfl
    | negSucc n =>
      obtain ⟨k, hk⟩ := h
      exact Int.noConfusion hk

theorem abs_neg (x : Q) (h : bleQ zeroQ x = false) : absQ x = negQ x := by
  cases x with
  | mk num den dp red =>
    cases num with
    | ofNat n =>
      have hn : ratPos.nn (A ⟨Int.ofNat n, den, dp, red⟩ (N zeroQ)) := by
        have e : A ⟨Int.ofNat n, den, dp, red⟩ (N zeroQ) = ⟨Int.ofNat n, den, dp, red⟩ := by
          show A ⟨Int.ofNat n, den, dp, red⟩ (N ratR.zero) = ⟨Int.ofNat n, den, dp, red⟩
          lib_ring
        rw [e]
        exact ⟨n, rfl⟩
      have ht := BleOf.ble_of_nn zeroQ _ hn
      rw [h] at ht
      exact Bool.noConfusion ht
    | negSucc n => rfl

theorem map1 (t : List Q) : sigMap [0, 1, 5] t = (loL (qOf [0, 1, 5] t) (mOf [0, 1, 5] t)).map cst := rfl
theorem map2 (t : List Q) : sigMap [1, 2, 5] t = (loL (qOf [1, 2, 5] t) (mOf [1, 2, 5] t)).map cst := rfl
theorem map3 (t : List Q) : sigMap [2, 3, 5] t = (loL (qOf [2, 3, 5] t) (mOf [2, 3, 5] t)).map cst := rfl
theorem map4 (t : List Q) : sigMap [0, 3, 5] t = (loL (qOf [0, 3, 5] t) (mOf [0, 3, 5] t)).map cst := rfl

/-- **Lower half hit exactly.** -/
theorem lo_hit (w : GQ)
    (h1 : ratPos.nn (A ratR.one (N (A w.1 w.2)))) (h2 : ratPos.nn (A ratR.one (N (A (N w.1) w.2))))
    (h3 : ratPos.nn (A ratR.one (A w.1 w.2))) (h4 : ratPos.nn (A ratR.one (N (A w.1 (N w.2))))) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧ sigMap s t = (loL w (A (absQ w.1) (absQ w.2))).map cst := by
  cases e1 : bleQ zeroQ w.1 with
  | true =>
    have p1 := nn_of_ble w.1 e1
    cases e2 : bleQ zeroQ w.2 with
    | true =>
      have p2 := nn_of_ble w.2 e2
      refine ⟨[0, 1, 5], [w.2, A ratR.one (N (A w.1 w.2))], memL_sound _ octK rfl, q1_in w p1 p2 h1, ?_⟩
      rw [map1, q1_hit5, m1_eq, abs_pos w.1 p1, abs_pos w.2 p2]
      all_goals rfl
    | false =>
      have p2 := nn_neg_of_ble w.2 e2
      refine ⟨[0, 3, 5], [N w.2, A ratR.one (N (A w.1 (N w.2)))], memL_sound _ octK rfl, ?_, ?_⟩
      · apply in2 _ _ p2 h4
        rw [zero_add_id]
        have e : A ratR.one (N (A (N w.2) (A ratR.one (N (A w.1 (N w.2)))))) = w.1 := by
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e]; exact p1
      · rw [map4, q4_hit5, m4_eq, abs_pos w.1 p1, abs_neg w.2 e2]
        all_goals rfl
  | false =>
    have p1 := nn_neg_of_ble w.1 e1
    cases e2 : bleQ zeroQ w.2 with
    | true =>
      have p2 := nn_of_ble w.2 e2
      refine ⟨[1, 2, 5], [N w.1, A ratR.one (N (A (N w.1) w.2))], memL_sound _ octK rfl, ?_, ?_⟩
      · apply in2 _ _ p1 h2
        rw [zero_add_id]
        have e : A ratR.one (N (A (N w.1) (A ratR.one (N (A (N w.1) w.2))))) = w.2 := by
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e]; exact p2
      · rw [map2, q2_hit5, m2_eq, abs_neg w.1 e1, abs_pos w.2 p2]
        all_goals rfl
    | false =>
      have p2 := nn_neg_of_ble w.2 e2
      refine ⟨[2, 3, 5], [N w.2, A ratR.one (A w.1 w.2)], memL_sound _ octK rfl, ?_, ?_⟩
      · apply in2 _ _ p2 h3
        rw [zero_add_id]
        have e : A ratR.one (N (A (N w.2) (A ratR.one (A w.1 w.2)))) = N w.1 := by
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e]; exact p1
      · rw [map3, q3_hit5, m3_eq, abs_neg w.1 e1, abs_neg w.2 e2]
        have e3 : N (A w.1 w.2) = A (negQ w.1) (negQ w.2) := by
          show N (A w.1 w.2) = A (N w.1) (N w.2)
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e3]
        all_goals rfl

end OctLoHit

#print axioms OctLoHit.abs_pos
#print axioms OctLoHit.abs_neg
#print axioms OctLoHit.map1
#print axioms OctLoHit.map2
#print axioms OctLoHit.map3
#print axioms OctLoHit.map4
#print axioms OctLoHit.lo_hit

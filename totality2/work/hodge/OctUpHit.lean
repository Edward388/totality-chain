/-
  hodge/OctUpHit.lean — HODGE goal HC-T1c-e4c (onto, upper half assembled): every Gaussian rational w with
  |w₁| + |w₂| ≤ 1 (stated as the four sign bounds ±w₁ ± w₂ ≤ 1) is hit exactly by an upper simplex of the
  octahedral triangulation: ∃ s ∈ octK, t ∈ Δ², σ_s(t) = [1 : w]. The quadrant is chosen by the rational sign tests
  bleQ 0 w₁, bleQ 0 w₂ (hodge/QBle), and the parameter t is the one of hodge/OctOnto1.
    nn_of_ble, nn_neg_of_ble    sign of a coordinate from the Bool test
    map1 … map4                 σ on the upper simplices is [1 : q(t)]
    up_hit                      the exact hit
  Lean 4 core plus hodge/OctOnto1, hodge/QBle. Proofs by hand.
-/
import hodge.OctOnto1
import hodge.QBle

namespace OctUpHit
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW OctOnto1 QBle

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_of_ble (x : Q) (h : bleQ zeroQ x = true) : ratPos.nn x := by
  have h1 := QLe.nn_sub_of_le (ble_true h)
  have e : subQ x zeroQ = x := by
    show A x (N ratR.zero) = x
    lib_ring
  rw [e] at h1; exact h1

theorem nn_neg_of_ble (x : Q) (h : bleQ zeroQ x = false) : ratPos.nn (N x) := by
  have h1 := QLe.nn_sub_of_le (ble_false h)
  have e : subQ zeroQ x = N x := by
    show A ratR.zero (N x) = N x
    lib_ring
  rw [e] at h1; exact h1

theorem map1 (t : List Q) : sigMap [0, 1, 4] t = [cst (oneQ, zeroQ), cst (qOf [0, 1, 4] t)] := rfl
theorem map2 (t : List Q) : sigMap [1, 2, 4] t = [cst (oneQ, zeroQ), cst (qOf [1, 2, 4] t)] := rfl
theorem map3 (t : List Q) : sigMap [2, 3, 4] t = [cst (oneQ, zeroQ), cst (qOf [2, 3, 4] t)] := rfl
theorem map4 (t : List Q) : sigMap [0, 3, 4] t = [cst (oneQ, zeroQ), cst (qOf [0, 3, 4] t)] := rfl

theorem zero_add_id (a b : Q) : A (A ratR.zero a) b = A a b := by lib_ring

/-- **Upper half hit exactly.** -/
theorem up_hit (w : GQ)
    (h1 : ratPos.nn (A ratR.one (N (A w.1 w.2)))) (h2 : ratPos.nn (A ratR.one (N (A (N w.1) w.2))))
    (h3 : ratPos.nn (A ratR.one (A w.1 w.2))) (h4 : ratPos.nn (A ratR.one (N (A w.1 (N w.2))))) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧ sigMap s t = [cst (oneQ, zeroQ), cst w] := by
  cases e1 : bleQ zeroQ w.1 with
  | true =>
    have p1 := nn_of_ble w.1 e1
    cases e2 : bleQ zeroQ w.2 with
    | true =>
      have p2 := nn_of_ble w.2 e2
      refine ⟨[0, 1, 4], [w.2, A ratR.one (N (A w.1 w.2))], memL_sound _ octK rfl, q1_in w p1 p2 h1, ?_⟩
      rw [map1, q1_hit]
    | false =>
      have p2 := nn_neg_of_ble w.2 e2
      refine ⟨[0, 3, 4], [N w.2, A ratR.one (N (A w.1 (N w.2)))], memL_sound _ octK rfl, ?_, ?_⟩
      · apply in2 _ _ p2 h4
        rw [zero_add_id]
        have e : A ratR.one (N (A (N w.2) (A ratR.one (N (A w.1 (N w.2)))))) = w.1 := by
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e]; exact p1
      · rw [map4, q4_hit]
  | false =>
    have p1 := nn_neg_of_ble w.1 e1
    cases e2 : bleQ zeroQ w.2 with
    | true =>
      have p2 := nn_of_ble w.2 e2
      refine ⟨[1, 2, 4], [N w.1, A ratR.one (N (A (N w.1) w.2))], memL_sound _ octK rfl, ?_, ?_⟩
      · apply in2 _ _ p1 h2
        rw [zero_add_id]
        have e : A ratR.one (N (A (N w.1) (A ratR.one (N (A (N w.1) w.2))))) = w.2 := by
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e]; exact p2
      · rw [map2, q2_hit]
    | false =>
      have p2 := nn_neg_of_ble w.2 e2
      refine ⟨[2, 3, 4], [N w.2, A ratR.one (A w.1 w.2)], memL_sound _ octK rfl, ?_, ?_⟩
      · apply in2 _ _ p2 h3
        rw [zero_add_id]
        have e : A ratR.one (N (A (N w.2) (A ratR.one (A w.1 w.2)))) = N w.1 := by
          generalize w.1 = a
          generalize w.2 = b
          lib_ring
        rw [e]; exact p1
      · rw [map3, q3_hit]

end OctUpHit

#print axioms OctUpHit.nn_of_ble
#print axioms OctUpHit.nn_neg_of_ble
#print axioms OctUpHit.map1
#print axioms OctUpHit.map2
#print axioms OctUpHit.map3
#print axioms OctUpHit.map4
#print axioms OctUpHit.zero_add_id
#print axioms OctUpHit.up_hit

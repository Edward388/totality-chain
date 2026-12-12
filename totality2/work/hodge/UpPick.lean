/-
  hodge/UpPick.lean — HODGE goal HC-T1c-e4c (onto, choice of the approximation index): for a point z = (z₀, z₁)
  with Cauchy coordinates, one of them bounded away from 0 (|z(n)|² ≥ ε² from some index on), and e > 0, there is
  an index N₀ with 4|z(n) − z(N₀)|² ≤ e²|z(n)|² for all n ≥ N₀ — the hypothesis of hodge/AngScale.up_lim for the
  fixed vector g = z(N₀). Take δ = e·ε/16 in the Cauchy condition: 8δ² ≤ e²ε².
    pos_mul2, k8_nn, pick_id     positivity of δ, 1 − 8/256 ≥ 0, the splitting identity
    z_low                        |z(n)|² ≥ ε² eventually
    pick                         the index N₀
  Lean 4 core plus hodge/P1OctC1, hodge/AngleW. Proofs by hand.
-/
import hodge.P1OctC1
import hodge.AngleW

namespace UpPick
open Open.HodgeF LibRat Open.RQ P1OctBox QAbs QLe TriangPt0 P1OctC1

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one
local notation "T4" => A T2 T2

theorem pos_mul2 (a b : Q) (ha : PosQ a) (hb : PosQ b) : PosQ (mulQ a b) := by
  apply pos_of _ (ratPos.nn_mul _ _ (nn_of_pos a ha) (nn_of_pos b hb))
  intro h0
  cases rat_noZD _ _ h0 with
  | inl h => exact ne_of_pos a ha h
  | inr h => exact ne_of_pos b hb h

set_option maxRecDepth 20000 in
theorem k8_nn : ratPos.nn (A ratR.one (N (M (A T4 T4) (M c16 c16)))) := ⟨31, rfl⟩

theorem pick_id (e ε c Z D0 D1 : Q) :
    A (M (M e e) Z) (N (M T4 (A D0 D1)))
      = A (A (A (M (M e e) (A Z (N (M ε ε))))
          (M (M (M e e) (M ε ε)) (A ratR.one (N (M (A T4 T4) (M c c))))))
          (M T4 (A (M (M (M e ε) c) (M (M e ε) c)) (N D0))))
        (M T4 (A (M (M (M e ε) c) (M (M e ε) c)) (N D1))) := by
  lib_ring

theorem low_id (p q s : Q) : A (A (A ratR.zero p) q) (N s) = A (A p (N s)) q := by
  lib_ring

theorem low_id2 (p q s : Q) : A (A (A ratR.zero p) q) (N s) = A (A q (N s)) p := by
  lib_ring

theorem g2nn (x : GQ) : ratPos.nn (gnorm2 x) := ratPos.nn_add _ _ (ratPos.nn_sq _) (ratPos.nn_sq _)

/-- |z(n)|² ≥ ε² from some index on. -/
theorem z_low (z0 z1 : CR) (hnz : NeZeroC z0 ∨ NeZeroC z1) :
    ∃ ε, PosQ ε ∧ ∃ N2, ∀ n, N2 ≤ n →
      ratPos.nn (A (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))) (N (M ε ε))) := by
  cases hnz with
  | inl h =>
    obtain ⟨ε, hε, N2, hN⟩ := h
    refine ⟨ε, hε, N2, fun n hn => ?_⟩
    rw [low_id]
    exact ratPos.nn_add _ _ (nn_sub_of_le (hN n hn)) (g2nn _)
  | inr h =>
    obtain ⟨ε, hε, N2, hN⟩ := h
    refine ⟨ε, hε, N2, fun n hn => ?_⟩
    rw [low_id2]
    exact ratPos.nn_add _ _ (nn_sub_of_le (hN n hn)) (g2nn _)

/-- **The approximation index for the upper chart.** -/
theorem pick (z0 z1 : CR) (h0 : CauchyC z0) (h1 : CauchyC z1) (hnz : NeZeroC z0 ∨ NeZeroC z1) (e : Q)
    (he : PosQ e) :
    ∃ N0, ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
      (N (M T4 (A (gnorm2 (gsub (z0 n) (z0 N0))) (gnorm2 (gsub (z1 n) (z1 N0))))))) := by
  obtain ⟨ε, hε, N2, hN2⟩ := z_low z0 z1 hnz
  have hδ : PosQ (mulQ (mulQ e ε) c16) := pos_mul2 _ _ (pos_mul2 _ _ he hε) (pos_of _ c16_nn c16_ne)
  obtain ⟨Na, ha⟩ := h0 _ hδ
  obtain ⟨Nb, hb⟩ := h1 _ hδ
  refine ⟨Na + Nb + N2, fun n hn => ?_⟩
  have hNa : Na ≤ Na + Nb + N2 := Nat.le_trans (Nat.le_add_right Na Nb) (Nat.le_add_right _ N2)
  have hNb : Nb ≤ Na + Nb + N2 := Nat.le_trans (Nat.le_add_left Nb Na) (Nat.le_add_right _ N2)
  have hN2' : N2 ≤ Na + Nb + N2 := Nat.le_add_left N2 (Na + Nb)
  have d0 := nn_sub_of_le (ha n (Na + Nb + N2) (Nat.le_trans hNa hn) hNa)
  have d1 := nn_sub_of_le (hb n (Na + Nb + N2) (Nat.le_trans hNb hn) hNb)
  rw [pick_id e ε c16]
  have hee : ratPos.nn (M e e) := ratPos.nn_sq e
  have h4 : ratPos.nn T4 := ratPos.nn_add _ _ (ratPos.nn_add _ _ one_nn one_nn) (ratPos.nn_add _ _ one_nn one_nn)
  exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _
    (ratPos.nn_mul _ _ hee (hN2 n (Nat.le_trans hN2' hn)))
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hee (ratPos.nn_sq ε)) k8_nn))
    (ratPos.nn_mul _ _ h4 d0)) (ratPos.nn_mul _ _ h4 d1)

end UpPick

#print axioms UpPick.pos_mul2
#print axioms UpPick.k8_nn
#print axioms UpPick.pick_id
#print axioms UpPick.low_id
#print axioms UpPick.low_id2
#print axioms UpPick.g2nn
#print axioms UpPick.z_low
#print axioms UpPick.pick

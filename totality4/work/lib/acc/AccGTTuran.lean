/-
  lib/acc/AccGTTuran.lean — T46 shared library, P vs NP cell 5' (round 1655, MixLB route (g3), step 6): independent
  sets from the degree sum. In a graph given by a Boolean adjacency test, a list L of vertices with degree sum
  sumD L = Σ_{v in L} cntA adj v L contains, for every D, an independent sub-list I with
  |L| (D+1) <= (D+1)^2 |I| + sumD L (turan_ind): drop the vertices of degree > D (their number is at most
  sumD L / (D+1)), then AccGreedyInd.greedy_ind on the rest. With D about 2 sumD L / |L| this is the Turán-type bound
  |I| >= |L|^2 / (4 sumD L + O(|L|)); used to pick restriction sets on which every bottom gate relates no pair
  (deterministic replacement of the random restriction in Grolmusz–Tardos Theorem 3.13).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGreedyInd

namespace LibAccGTTuran
open LibAccGreedyInd

/-- the vertices of L whose degree in L0 is at most D. -/
def light (adj : Nat → Nat → Bool) (L0 : List Nat) (D : Nat) : List Nat → List Nat
  | [] => []
  | v :: L => cond (Nat.ble (cntA adj v L0) D) (v :: light adj L0 D L) (light adj L0 D L)

/-- the sum of the degrees (in L0) of the vertices of L. -/
def sumD (adj : Nat → Nat → Bool) (L0 : List Nat) : List Nat → Nat
  | [] => 0
  | v :: L => cntA adj v L0 + sumD adj L0 L

theorem ble_gt {a b : Nat} (h : Nat.ble a b = false) : b + 1 ≤ a := by
  cases Nat.lt_or_ge b a with
  | inl hl => exact hl
  | inr hg => rw [Nat.ble_eq_true_of_le hg] at h; exact Bool.noConfusion h

/-- **few heavy vertices.** -/
theorem len_light (adj : Nat → Nat → Bool) (L0 : List Nat) (D : Nat) : ∀ L : List Nat,
    L.length * (D + 1) ≤ (light adj L0 D L).length * (D + 1) + sumD adj L0 L
  | [] => (show 0 * (D + 1) ≤ 0 * (D + 1) + 0 from Nat.le_refl _)
  | v :: L => by
    have ih := len_light adj L0 D L
    show (L.length + 1) * (D + 1) ≤ (cond (Nat.ble (cntA adj v L0) D) (v :: light adj L0 D L) (light adj L0 D L)).length * (D + 1) +
      (cntA adj v L0 + sumD adj L0 L)
    cases hb : Nat.ble (cntA adj v L0) D with
    | true =>
      show (L.length + 1) * (D + 1) ≤ ((light adj L0 D L).length + 1) * (D + 1) + (cntA adj v L0 + sumD adj L0 L)
      rw [Nat.succ_mul, Nat.succ_mul]
      have := Nat.add_le_add_right ih (D + 1)
      exact Nat.le_trans (Nat.le_trans this (Nat.le_of_eq (by
        generalize (light adj L0 D L).length * (D + 1) = A
        generalize sumD adj L0 L = B
        rw [Nat.add_assoc, Nat.add_comm B (D + 1), ← Nat.add_assoc]))) (Nat.add_le_add_left (le_add_l2 _ _) _)
    | false =>
      show (L.length + 1) * (D + 1) ≤ (light adj L0 D L).length * (D + 1) + (cntA adj v L0 + sumD adj L0 L)
      rw [Nat.succ_mul]
      have h2 := Nat.add_le_add ih (ble_gt hb)
      exact Nat.le_trans h2 (Nat.le_of_eq (by
        generalize (light adj L0 D L).length * (D + 1) = A
        generalize sumD adj L0 L = B
        generalize cntA adj v L0 = C
        rw [Nat.add_assoc, Nat.add_comm B C]))

theorem mem_light (adj : Nat → Nat → Bool) (L0 : List Nat) (D : Nat) : ∀ (L : List Nat) (w : Nat),
    w ∈ light adj L0 D L → w ∈ L ∧ cntA adj w L0 ≤ D
  | [], _, h => nomatch h
  | v :: L, w, h => by
    cases hb : Nat.ble (cntA adj v L0) D with
    | true =>
      have h' : w ∈ v :: light adj L0 D L := by
        have e : light adj L0 D (v :: L) = v :: light adj L0 D L := by
          show cond (Nat.ble (cntA adj v L0) D) _ _ = _
          rw [hb]; rfl
        rw [← e]; exact h
      cases h' with
      | head => exact ⟨List.Mem.head L, Nat.le_of_ble_eq_true hb⟩
      | tail _ ht =>
        have r := mem_light adj L0 D L w ht
        exact ⟨List.Mem.tail v r.1, r.2⟩
    | false =>
      have h' : w ∈ light adj L0 D L := by
        have e : light adj L0 D (v :: L) = light adj L0 D L := by
          show cond (Nat.ble (cntA adj v L0) D) _ _ = _
          rw [hb]; rfl
        rw [← e]; exact h
      have r := mem_light adj L0 D L w h'
      exact ⟨List.Mem.tail v r.1, r.2⟩

theorem cntA_light (adj : Nat → Nat → Bool) (L0 : List Nat) (D w : Nat) : ∀ L : List Nat,
    cntA adj w (light adj L0 D L) ≤ cntA adj w L
  | [] => Nat.le_refl 0
  | v :: L => by
    have ih := cntA_light adj L0 D w L
    show cntA adj w (cond (Nat.ble (cntA adj v L0) D) (v :: light adj L0 D L) (light adj L0 D L)) ≤
      cond (adj w v) 1 0 + cntA adj w L
    cases Nat.ble (cntA adj v L0) D with
    | true => exact Nat.add_le_add_left ih _
    | false => exact Nat.le_trans ih (le_add_l2 _ _)

/-- **Turán-type independent sets.** -/
theorem turan_ind (adj : Nat → Nat → Bool) (L : List Nat) (D : Nat) :
    ∃ I : List Nat, (∀ v, v ∈ I → v ∈ L) ∧ indep adj I ∧
      L.length * (D + 1) ≤ (D + 1) * ((D + 1) * I.length) + sumD adj L L := by
  obtain ⟨I, hI, hind, hlen⟩ := greedy_ind adj D (light adj L D L).length (light adj L D L) (Nat.le_refl _)
    (fun v hv => Nat.le_trans (cntA_light adj L D v L) (mem_light adj L D L v hv).2)
  refine ⟨I, fun v hv => (mem_light adj L D L v (hI v hv)).1, hind, ?_⟩
  have h1 := len_light adj L D L
  have h2 := Nat.mul_le_mul_right (D + 1) hlen
  rw [Nat.mul_comm ((D + 1) * I.length) (D + 1)] at h2
  exact Nat.le_trans h1 (Nat.add_le_add_right h2 _)

end LibAccGTTuran

#print axioms LibAccGTTuran.ble_gt
#print axioms LibAccGTTuran.len_light
#print axioms LibAccGTTuran.mem_light
#print axioms LibAccGTTuran.cntA_light
#print axioms LibAccGTTuran.turan_ind

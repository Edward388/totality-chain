/-
  lib/acc/AccGreedyInd.lean — T46 shared library, P vs NP cell 5' (round 658). **Greedy independent sets.** In a
  graph given by a Boolean adjacency test, a list L of vertices in which every vertex has at most d neighbours in L
  contains an independent sub-list I (each vertex non-adjacent to the later ones) with |L| <= (d + 1) |I|
  (greedy_ind). Used with AccTop6G: bounded gate-sharing degree forces ten pairwise gate-disjoint inputs.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi
namespace LibAccGreedyInd
set_option autoImplicit false

theorem le_add_l2 (a b : Nat) : b ≤ a + b := by
  rw [Nat.add_comm]; exact Nat.le_add_right b a

/-- Number of neighbours of v in L. -/
def cntA (adj : Nat → Nat → Bool) (v : Nat) : List Nat → Nat
  | [] => 0
  | u :: L => cond (adj v u) 1 0 + cntA adj v L

/-- L without the neighbours of v. -/
def flt (adj : Nat → Nat → Bool) (v : Nat) : List Nat → List Nat
  | [] => []
  | u :: L => cond (adj v u) (flt adj v L) (u :: flt adj v L)

/-- Each vertex is non-adjacent to all later ones. -/
def indep (adj : Nat → Nat → Bool) : List Nat → Prop
  | [] => True
  | v :: I => (∀ u, u ∈ I → adj v u = false) ∧ indep adj I

theorem len_flt (adj : Nat → Nat → Bool) (v : Nat) : ∀ L : List Nat, (flt adj v L).length + cntA adj v L = L.length
  | [] => rfl
  | u :: L => by
    have ih := len_flt adj v L
    cases h : adj v u with
    | true =>
      have e1 : flt adj v (u :: L) = flt adj v L := by show cond (adj v u) _ _ = _; rw [h]; rfl
      have e2 : cntA adj v (u :: L) = 1 + cntA adj v L := by show cond (adj v u) 1 0 + _ = _; rw [h]; rfl
      rw [e1, e2, List.length_cons, ← ih]; lib_nat
    | false =>
      have e1 : flt adj v (u :: L) = u :: flt adj v L := by show cond (adj v u) _ _ = _; rw [h]; rfl
      have e2 : cntA adj v (u :: L) = 0 + cntA adj v L := by show cond (adj v u) 1 0 + _ = _; rw [h]; rfl
      rw [e1, e2, List.length_cons, List.length_cons, ← ih]; lib_nat

theorem mem_flt (adj : Nat → Nat → Bool) (v : Nat) : ∀ (L : List Nat) (w : Nat), w ∈ flt adj v L →
    w ∈ L ∧ adj v w = false
  | [], _, h => nomatch h
  | u :: L, w, h => by
    cases hu : adj v u with
    | true =>
      have h2 : w ∈ flt adj v L := by
        have e : flt adj v (u :: L) = flt adj v L := by show cond (adj v u) _ _ = _; rw [hu]; rfl
        rw [e] at h; exact h
      obtain ⟨m, a⟩ := mem_flt adj v L w h2
      exact ⟨List.Mem.tail _ m, a⟩
    | false =>
      have e : flt adj v (u :: L) = u :: flt adj v L := by show cond (adj v u) _ _ = _; rw [hu]; rfl
      rw [e] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hu⟩
      | tail _ h2 =>
        obtain ⟨m, a⟩ := mem_flt adj v L w h2
        exact ⟨List.Mem.tail _ m, a⟩

theorem cntA_flt (adj : Nat → Nat → Bool) (v w : Nat) : ∀ L : List Nat, cntA adj w (flt adj v L) ≤ cntA adj w L
  | [] => Nat.le_refl _
  | u :: L => by
    have ih := cntA_flt adj v w L
    cases hu : adj v u with
    | true =>
      have e : flt adj v (u :: L) = flt adj v L := by show cond (adj v u) _ _ = _; rw [hu]; rfl
      rw [e]
      exact Nat.le_trans ih (by show cntA adj w L ≤ cond (adj w u) 1 0 + cntA adj w L; exact le_add_l2 _ _)
    | false =>
      have e : flt adj v (u :: L) = u :: flt adj v L := by show cond (adj v u) _ _ = _; rw [hu]; rfl
      rw [e]
      show cond (adj w u) 1 0 + cntA adj w (flt adj v L) ≤ cond (adj w u) 1 0 + cntA adj w L
      exact Nat.add_le_add_left ih _

/-- **Greedy: |L| <= (d + 1) |I| for an independent sub-list I.** -/
theorem greedy_ind (adj : Nat → Nat → Bool) (d : Nat) : ∀ (fuel : Nat) (L : List Nat), L.length ≤ fuel →
    (∀ v, v ∈ L → cntA adj v L ≤ d) →
    ∃ I : List Nat, (∀ v, v ∈ I → v ∈ L) ∧ indep adj I ∧ L.length ≤ (d + 1) * I.length
  | _, [], _, _ => ⟨[], (fun _ h => nomatch h), trivial, Nat.zero_le _⟩
  | 0, _ :: _, hf, _ => absurd hf (Nat.not_succ_le_zero _)
  | fuel + 1, v :: T, hf, hd => by
    have hT : ∀ w, w ∈ T → w ∈ v :: T := fun w h => List.Mem.tail _ h
    have hlen := len_flt adj v T
    have hdv : cntA adj v T ≤ d := by
      have := hd v (List.Mem.head _)
      exact Nat.le_trans (le_add_l2 _ _) this
    have hf' : (flt adj v T).length ≤ fuel := by
      have h1 : (flt adj v T).length ≤ T.length := by rw [← hlen]; exact Nat.le_add_right _ _
      exact Nat.le_trans h1 (Nat.le_of_succ_le_succ hf)
    have hd' : ∀ w, w ∈ flt adj v T → cntA adj w (flt adj v T) ≤ d := by
      intro w hw
      have hwT := (mem_flt adj v T w hw).1
      refine Nat.le_trans (cntA_flt adj v w T) (Nat.le_trans (le_add_l2 _ _) (hd w (hT w hwT)))
    obtain ⟨I, hI, hind, hle⟩ := greedy_ind adj d fuel (flt adj v T) hf' hd'
    refine ⟨v :: I, ?_, ⟨fun u hu => (mem_flt adj v T u (hI u hu)).2, hind⟩, ?_⟩
    · intro w hw
      cases hw with
      | head => exact List.Mem.head _
      | tail _ h2 => exact hT w (mem_flt adj v T w (hI w h2)).1
    · show T.length + 1 ≤ (d + 1) * (I.length + 1)
      rw [← hlen, Nat.mul_succ, Nat.add_assoc]
      exact Nat.add_le_add hle (Nat.succ_le_succ hdv)

end LibAccGreedyInd

#print axioms LibAccGreedyInd.le_add_l2
#print axioms LibAccGreedyInd.cntA
#print axioms LibAccGreedyInd.flt
#print axioms LibAccGreedyInd.indep
#print axioms LibAccGreedyInd.len_flt
#print axioms LibAccGreedyInd.mem_flt
#print axioms LibAccGreedyInd.cntA_flt
#print axioms LibAccGreedyInd.greedy_ind

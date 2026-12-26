/-
  lib/acc/AccMaxBound.lean — T46 shared library, P vs NP cell 5' (round 1137). Gate count of a low-degree XOR of
  MOD_3 gates is at least the largest support size plus one: supports are turned into duplicate-free position lists
  (supL, with size cnt), a support of largest size is contained in no other gate's support (cnt_eq: a subset of no
  smaller size is the same set), and the facet lemma at threshold T (LibAccFacetLow.facet_lowdeg) applies (max_bound).
    supL, cnt, mem_supL, supL_mem, supL_nomem, nd_supL, len_supL, allL_supL, cnt_mono, cnt_eq, max_bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLowDeriv
namespace LibAccMaxBound
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccFacetList (memB nd allL allL_t beqT)
open LibAccFacetLow (LowD facet_lowdeg)
open LibAccSubXor (bself)

/-- Positions below n where P holds, as a duplicate-free list. -/
def supL (P : Nat → Bool) : Nat → List Nat
  | 0 => []
  | k + 1 => cond (P k) (k :: supL P k) (supL P k)

/-- Number of positions below n where P holds. -/
def cnt (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt P k + cond (P k) 1 0

theorem mem_supL (P : Nat → Bool) : ∀ n j, memB (supL P n) j = true → P j = true ∧ j < n
  | 0, _, h => Bool.noConfusion h
  | k + 1, j, h => by
    cases a : P k
    · have h' : memB (supL P k) j = true := by
        have q : memB (cond (P k) (k :: supL P k) (supL P k)) j = true := h
        rw [a] at q; exact q
      obtain ⟨p, l⟩ := mem_supL P k j h'
      exact ⟨p, Nat.lt_succ_of_lt l⟩
    · have q : memB (cond (P k) (k :: supL P k) (supL P k)) j = true := h
      rw [a] at q
      have q' : (Nat.beq j k || memB (supL P k) j) = true := q
      cases b : Nat.beq j k
      · rw [b, Bool.false_or] at q'
        obtain ⟨p, l⟩ := mem_supL P k j q'
        exact ⟨p, Nat.lt_succ_of_lt l⟩
      · rw [beqT j k b]; exact ⟨a, Nat.lt_succ_self k⟩

theorem supL_mem (P : Nat → Bool) : ∀ n j, P j = true → j < n → memB (supL P n) j = true
  | 0, _, _, l => absurd l (Nat.not_lt_zero _)
  | k + 1, j, p, l => by
    show memB (cond (P k) (k :: supL P k) (supL P k)) j = true
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | .inl e =>
      rw [e] at p; rw [p, e]
      show (Nat.beq k k || memB (supL P k) k) = true
      rw [bself]; rfl
    | .inr l' =>
      have ih := supL_mem P k j p l'
      cases P k
      · exact ih
      · show (Nat.beq j k || memB (supL P k) j) = true
        rw [ih, Bool.or_true]

theorem supL_nomem (P : Nat → Bool) (n : Nat) : memB (supL P n) n = false := by
  cases a : memB (supL P n) n
  · rfl
  · exact absurd (mem_supL P n n a).2 (Nat.lt_irrefl n)

theorem nd_supL (P : Nat → Bool) : ∀ n, nd (supL P n) = true
  | 0 => rfl
  | k + 1 => by
    show nd (cond (P k) (k :: supL P k) (supL P k)) = true
    cases P k
    · exact nd_supL P k
    · show (!memB (supL P k) k && nd (supL P k)) = true
      rw [supL_nomem, nd_supL P k]; rfl

theorem len_supL (P : Nat → Bool) : ∀ n, (supL P n).length = cnt P n
  | 0 => rfl
  | k + 1 => by
    show (cond (P k) (k :: supL P k) (supL P k)).length = cnt P k + cond (P k) 1 0
    cases P k
    · exact len_supL P k
    · show (supL P k).length + 1 = cnt P k + 1
      rw [len_supL P k]

theorem allL_supL (P Q : Nat → Bool) (n : Nat) (h : allL Q (supL P n) = true) : ∀ j, j < n → P j = true → Q j = true :=
  fun j l p => allL_t Q (supL P n) h j (supL_mem P n j p l)

theorem cnt_mono (P Q : Nat → Bool) : ∀ n, (∀ j, j < n → P j = true → Q j = true) → cnt P n ≤ cnt Q n
  | 0, _ => Nat.le_refl 0
  | k + 1, h => by
    show cnt P k + cond (P k) 1 0 ≤ cnt Q k + cond (Q k) 1 0
    have ih := cnt_mono P Q k (fun j l p => h j (Nat.lt_succ_of_lt l) p)
    cases a : P k
    · exact Nat.le_trans ih (Nat.le_add_right _ _)
    · rw [h k (Nat.lt_succ_self k) a]; exact Nat.succ_le_succ ih

/-- **A subset of no smaller size is the same set.** -/
theorem cnt_eq (P Q : Nat → Bool) : ∀ n, (∀ j, j < n → P j = true → Q j = true) → cnt Q n ≤ cnt P n →
    ∀ j, j < n → P j = Q j
  | 0, _, _, j, l => absurd l (Nat.not_lt_zero j)
  | k + 1, h, hc, j, l => by
    have hk : ∀ j, j < k → P j = true → Q j = true := fun j l p => h j (Nat.lt_succ_of_lt l) p
    have mono := cnt_mono P Q k hk
    have hc' : cnt Q k + cond (Q k) 1 0 ≤ cnt P k + cond (P k) 1 0 := hc
    have both : cnt Q k ≤ cnt P k ∧ P k = Q k := by
      cases a : P k
      · cases b : Q k
        · rw [a, b] at hc'; exact ⟨hc', rfl⟩
        · rw [a, b] at hc'
          exact absurd (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hc') mono) (Nat.lt_irrefl _)
      · rw [h k (Nat.lt_succ_self k) a] at hc' ⊢
        rw [a] at hc'
        exact ⟨Nat.le_of_succ_le_succ hc', rfl⟩
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | .inl e => rw [e]; exact both.2
    | .inr l' => exact cnt_eq P Q k hk both.1 j l'

/-- **Gate count at least largest support size plus one.** A degree-below-T XOR of MOD_3 gates (T >= 3) whose
  supports below n are pairwise different: if gate g0 has a support of largest size, of size at least T + 1, and a
  non-constant table, there are at least that size plus one gates. -/
theorem max_bound (n r T : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (g0 : Nat)
    (hD : LowD n r T S t) (hT3 : 3 ≤ T) (hfan : T + 1 ≤ cnt (S g0) n)
    (hdist : ∀ g, g < r → g ≠ g0 → (∀ j, j < n → S g0 j = S g j) → False)
    (hmax : ∀ g, g < r → cnt (S g) n ≤ cnt (S g0) n) (hg0 : g0 < r) (hnc : nc (t g0) = true) :
    cnt (S g0) n + 1 ≤ r := by
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.le_trans (Nat.succ_le_succ hT3) hfan)
  have hk' : cnt (S g0) n = k + 4 := by rw [← hk, Nat.add_comm]
  have hT : T ≤ k + 3 := Nat.le_of_succ_le_succ (show T + 1 ≤ k + 3 + 1 by rw [← hk']; exact hfan)
  have hlen : (supL (S g0) n).length = k + 4 := by rw [len_supL]; exact hk'
  have hlt : ∀ j, memB (supL (S g0) n) j = true → j < n := fun j h => (mem_supL (S g0) n j h).2
  have hc0 : allL (S g0) (supL (S g0) n) = true :=
    LibAccFacetLemma.allL_of_mem _ _ (fun j h => (mem_supL (S g0) n j h).1)
  have huniq : ∀ g, g < r → g ≠ g0 → allL (S g) (supL (S g0) n) = false := fun g hg hne => by
    cases a : allL (S g) (supL (S g0) n)
    · rfl
    · exact absurd (cnt_eq (S g0) (S g) n (allL_supL (S g0) (S g) n a) (hmax g hg)) (hdist g hg hne)
  rw [hk']
  exact facet_lowdeg n r k S t (supL (S g0) n) g0 (nd_supL (S g0) n) hlen hlt T hD hT hg0 hc0 huniq hnc

end LibAccMaxBound

#print axioms LibAccMaxBound.mem_supL
#print axioms LibAccMaxBound.supL_mem
#print axioms LibAccMaxBound.supL_nomem
#print axioms LibAccMaxBound.nd_supL
#print axioms LibAccMaxBound.len_supL
#print axioms LibAccMaxBound.allL_supL
#print axioms LibAccMaxBound.cnt_mono
#print axioms LibAccMaxBound.cnt_eq
#print axioms LibAccMaxBound.max_bound

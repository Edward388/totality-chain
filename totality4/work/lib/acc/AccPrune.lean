/-
  lib/acc/AccPrune.lean — T46 shared library (P vs NP cell 5' round 1729, wires_to_gates, the prune step).
  Free inputs F (u < n) and lower gates i < K with weights w i u; every gate sees at most one free input (as given by
  LibAccFlatGate.flat_layer). For a set C of chosen gates, keep only the free inputs seen by chosen gates alone:
  F' u = F u && (all i < K: w i u = 0 or C i). Then every gate outside C sees no input of F' (prune_off, so it is
  constant once the inputs outside F' are fixed), and the count drops by at most the number of gates outside C:
  #F <= #F' + #(not C) (prune_count).
    sm, allK, bI, sm_le, sm_leB, sm_add, sm_swap, sm_zero, sm_term, sm_one, allK_true, allK_wit, keep, loss, prune_pt, prune_off,
    prune_count
  Lean 4 core only, proofs by hand, no axioms.
-/

namespace LibAccPrune
set_option autoImplicit false

def sm (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sm f n + f n

def allK (q : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allK q k && q k

def bI (b : Bool) : Nat := cond b 1 0

theorem sm_le (f g : Nat → Nat) (h : ∀ u, f u ≤ g u) : ∀ n, sm f n ≤ sm g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sm_le f g h n) (h n)

theorem sm_leB (f g : Nat → Nat) : ∀ n, (∀ u, u < n → f u ≤ g u) → sm f n ≤ sm g n
  | 0, _ => Nat.le_refl 0
  | n + 1, h => Nat.add_le_add (sm_leB f g n (fun u hu => h u (Nat.lt_succ_of_lt hu))) (h n (Nat.lt_succ_self n))

theorem sm_add (f g : Nat → Nat) : ∀ n, sm (fun u => f u + g u) n = sm f n + sm g n
  | 0 => rfl
  | n + 1 => by
    show sm (fun u => f u + g u) n + (f n + g n) = (sm f n + f n) + (sm g n + g n)
    rw [sm_add f g n, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (f n) (sm g n) (g n)]

theorem sm_swap (k : Nat → Nat → Nat) (K : Nat) : ∀ n, sm (fun u => sm (fun i => k i u) K) n = sm (fun i => sm (k i) n) K
  | 0 => by
    show 0 = sm (fun i => 0) K
    exact (sm_zero_c K).symm
  | n + 1 => by
    show sm (fun u => sm (fun i => k i u) K) n + sm (fun i => k i n) K = sm (fun i => sm (k i) n + k i n) K
    rw [sm_swap k K n, sm_add (fun i => sm (k i) n) (fun i => k i n) K]
where
  sm_zero_c : ∀ K, sm (fun _ => 0) K = 0
    | 0 => rfl
    | K + 1 => by show sm (fun _ => 0) K + 0 = 0; rw [sm_zero_c K]

theorem sm_zero (f : Nat → Nat) : ∀ n, (∀ u, u < n → f u = 0) → sm f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sm f n + f n = 0
    rw [sm_zero f n (fun u hu => h u (Nat.lt_succ_of_lt hu)), h n (Nat.lt_succ_self n)]

theorem sm_term (f : Nat → Nat) (i : Nat) : ∀ n, i < n → f i ≤ sm f n
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show f i ≤ sm f n + f n
    cases Nat.lt_or_ge i n with
    | inl hl => exact Nat.le_trans (sm_term f i n hl) (Nat.le_add_right _ _)
    | inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact Nat.le_add_left _ _

/-- a 0/1 sum with at most one 1 is at most 1. -/
theorem sm_one (p : Nat → Bool) : ∀ n, (∀ u1 u2, u1 < n → u2 < n → p u1 = true → p u2 = true → u1 = u2) →
    sm (fun u => bI (p u)) n ≤ 1
  | 0, _ => Nat.zero_le 1
  | n + 1, h => by
    show sm (fun u => bI (p u)) n + bI (p n) ≤ 1
    cases ep : p n with
    | false =>
      show sm (fun u => bI (p u)) n + 0 ≤ 1
      rw [Nat.add_zero]
      exact sm_one p n (fun u1 u2 h1 h2 => h u1 u2 (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2))
    | true =>
      have z : sm (fun u => bI (p u)) n = 0 := sm_zero _ n (fun u hu => by
        cases eu : p u with
        | false => rfl
        | true =>
          have := h u n (Nat.lt_succ_of_lt hu) (Nat.lt_succ_self n) eu ep
          rw [this] at hu; exact absurd hu (Nat.lt_irrefl n))
      rw [z]; exact Nat.le_refl _

theorem allK_true (q : Nat → Bool) : ∀ K, allK q K = true → ∀ i, i < K → q i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | K + 1, h, i, hi => by
    have h' : (allK q K && q K) = true := h
    cases e1 : allK q K with
    | false => rw [e1] at h'; exact Bool.noConfusion h'
    | true =>
      rw [e1] at h'
      cases Nat.lt_or_ge i K with
      | inl hl => exact allK_true q K e1 i hl
      | inr hg =>
        have e : i = K := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [e]; exact h'

theorem allK_wit (q : Nat → Bool) : ∀ K, allK q K = false → ∃ i, i < K ∧ q i = false
  | 0, h => Bool.noConfusion h
  | K + 1, h => by
    have h' : (allK q K && q K) = false := h
    cases e1 : allK q K with
    | false =>
      match allK_wit q K e1 with
      | ⟨i, hi, hq⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, hq⟩
    | true =>
      rw [e1] at h'
      exact ⟨K, Nat.lt_succ_self K, h'⟩

/-- the kept-input test. -/
def keep (K : Nat) (w : Nat → Nat → Nat) (C : Nat → Bool) (u : Nat) : Bool :=
  allK (fun i => Nat.beq (w i u) 0 || C i) K

/-- the per-gate loss indicator. -/
def loss (w : Nat → Nat → Nat) (C F : Nat → Bool) (i u : Nat) : Nat :=
  bI (!C i && F u && !Nat.beq (w i u) 0)

/-- **prune_pt**: one free input is kept or lost to some gate outside C. -/
theorem prune_pt (K : Nat) (w : Nat → Nat → Nat) (C F : Nat → Bool) (u : Nat) :
    bI (F u) ≤ bI (F u && keep K w C u) + sm (fun i => loss w C F i u) K := by
  cases eF : F u with
  | false => exact Nat.zero_le _
  | true =>
    cases ek : keep K w C u with
    | true => exact Nat.le_add_right _ _
    | false =>
      match allK_wit _ K ek with
      | ⟨i, hi, hq⟩ =>
        have hb : Nat.beq (w i u) 0 = false ∧ C i = false := by
          cases e1 : Nat.beq (w i u) 0 with
          | true => rw [e1] at hq; exact Bool.noConfusion hq
          | false =>
            rw [e1] at hq
            exact ⟨rfl, hq⟩
        have one : loss w C F i u = 1 := by
          show bI (!C i && F u && !Nat.beq (w i u) 0) = 1
          rw [hb.2, eF, hb.1]; rfl
        have := sm_term (fun i => loss w C F i u) i K hi
        rw [one] at this
        exact Nat.le_trans this (Nat.le_add_left _ _)

/-- **prune_off**: a gate outside C sees no kept free input. -/
theorem prune_off (K : Nat) (w : Nat → Nat → Nat) (C F : Nat → Bool) (i u : Nat) (hi : i < K) (hC : C i = false)
    (hk : (F u && keep K w C u) = true) : w i u = 0 := by
  cases eF : F u with
  | false => rw [eF] at hk; exact Bool.noConfusion hk
  | true =>
    rw [eF] at hk
    have := allK_true _ K hk i hi
    cases e1 : Nat.beq (w i u) 0 with
    | true => exact Nat.eq_of_beq_eq_true e1
    | false => rw [e1, hC] at this; exact Bool.noConfusion this

/-- **prune_count**: #F <= #F' + #(gates outside C), when every gate sees at most one free input. -/
theorem prune_count (K n : Nat) (w : Nat → Nat → Nat) (C F : Nat → Bool)
    (h1 : ∀ i u1 u2, i < K → u1 < n → u2 < n → F u1 = true → F u2 = true → w i u1 ≠ 0 → w i u2 ≠ 0 → u1 = u2) :
    sm (fun u => bI (F u)) n ≤ sm (fun u => bI (F u && keep K w C u)) n + sm (fun i => bI (!C i)) K := by
  have step1 := sm_le _ _ (fun u => prune_pt K w C F u) n
  rw [sm_add (fun u => bI (F u && keep K w C u)) (fun u => sm (fun i => loss w C F i u) K) n,
    sm_swap (fun i u => loss w C F i u) K n] at step1
  refine Nat.le_trans step1 (Nat.add_le_add_left (sm_leB _ _ K (fun i hl => ?_)) _)
  show sm (loss w C F i) n ≤ bI (!C i)
  · cases eC : C i with
    | true =>
      exact Nat.le_of_eq (sm_zero _ n (fun u _ => by
        show bI (!C i && F u && !Nat.beq (w i u) 0) = 0
        rw [eC]; rfl))
    | false =>
      show sm (fun u => bI (!C i && F u && !Nat.beq (w i u) 0)) n ≤ 1
      exact sm_one _ n (fun u1 u2 hu1 hu2 p1 p2 => by
        have g : ∀ u, (!C i && F u && !Nat.beq (w i u) 0) = true → F u = true ∧ w i u ≠ 0 := by
          intro u hp
          rw [eC] at hp
          cases eF : F u with
          | false => rw [eF] at hp; exact Bool.noConfusion hp
          | true =>
            rw [eF] at hp
            cases eb : Nat.beq (w i u) 0 with
            | true => rw [eb] at hp; exact Bool.noConfusion hp
            | false => exact ⟨rfl, fun e => by rw [e] at eb; exact Bool.noConfusion eb⟩
        exact h1 i u1 u2 hl hu1 hu2 (g u1 p1).1 (g u2 p2).1 (g u1 p1).2 (g u2 p2).2)

end LibAccPrune

#print axioms LibAccPrune.sm_le
#print axioms LibAccPrune.sm_leB
#print axioms LibAccPrune.sm_add
#print axioms LibAccPrune.sm_swap
#print axioms LibAccPrune.sm_zero
#print axioms LibAccPrune.sm_term
#print axioms LibAccPrune.sm_one
#print axioms LibAccPrune.allK_true
#print axioms LibAccPrune.allK_wit
#print axioms LibAccPrune.prune_pt
#print axioms LibAccPrune.prune_off
#print axioms LibAccPrune.prune_count

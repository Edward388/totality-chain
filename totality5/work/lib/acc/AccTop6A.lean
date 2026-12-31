/-
  lib/acc/AccTop6A.lean — T46 shared library, P vs NP cell 5' (round 661). **Averaged gate-sharing degree.** For a
  depth-2 MOD_6 circuit (MOD_6 top table) computing bit 1 of the input count on n inputs with repetition-free
  supports, every list L of positions in which each position shares a bottom gate with at most d positions of L has
  |L| <= 9 (d + 1) (share_L), and for every threshold d, (d + 1) n <= 9 (d + 1)^2 + sum_v deg v (share_avg), where
  deg v is the number of positions sharing a gate with v. With deg v <= D * (number of gates at v) this gives
  wires >= n^2 / (36 D) for circuits whose gates all have fan-in at most D.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6W
namespace LibAccTop6A
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6G (getB)
open LibAccTop6C (ce topsum Gate circ_ten)
open LibAccGreedyInd (cntA flt indep le_add_l2)
open LibAccTop6W (inS sh sh_of ndS nd mask mask_len mask_mem mask_cnt indep_pair ce_le greedy_nd rng rng_lt rng_nd rng_len)
open LibMod (md)

/-- **Any list of positions with in-list sharing degree <= d has at most 9 (d + 1) entries.** -/
theorem share_L (n d : Nat) (C : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x C)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) (L : List Nat) (hL : nd L) (hLn : ∀ v, v ∈ L → v < n)
    (hdeg : ∀ v, v ∈ L → cntA (sh C) v L ≤ d) : L.length ≤ 9 * (d + 1) := by
  obtain ⟨I, hI, hind, hndI, hle⟩ := greedy_nd (sh C) d L.length L (Nat.le_refl _) hL hdeg
  have hIlt : ∀ v, v ∈ I → v < n := fun v hv => hLn v (hI v hv)
  have hpw : ∀ a b, a ∈ I → b ∈ I → a ≠ b → ∀ g, g ∈ C → inS a g.1 = true → inS b g.1 = true → False := by
    intro a b ha hb hab g hg hia hib
    cases indep_pair (sh C) I a b hind ha hb hab with
    | inl h1 => rw [sh_of C g a b hg hia hib] at h1; exact Bool.noConfusion h1
    | inr h1 => rw [sh_of C g b a hg hib hia] at h1; exact Bool.noConfusion h1
  have hce : ∀ g, g ∈ C → ce (mask n I) g.1 ≤ 1 := fun g hg =>
    ce_le (mask n I) I (mask_mem n I) g.1 g.1 (hS g hg)
      (fun _ hu => hu) (fun a b ha hb hab hia hib => hpw a b ha hb hab g hg hia hib)
  have h10 := circ_ten n C h hC (mask n I) (mask_len n I) hce
  rw [mask_cnt n I hndI hIlt] at h10
  rw [Nat.mul_comm 9 (d + 1)]
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (show I.length < 9 + 1 from h10)))

/-- Filter by a Boolean predicate. -/
def fl (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | u :: L => cond (p u) (u :: fl p L) (fl p L)

theorem mem_fl (p : Nat → Bool) : ∀ (L : List Nat) (w : Nat), w ∈ fl p L → w ∈ L ∧ p w = true
  | [], _, h => nomatch h
  | u :: L, w, h => by
    cases hu : p u with
    | true =>
      have e : fl p (u :: L) = u :: fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      rw [e] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hu⟩
      | tail _ h2 => obtain ⟨m, a⟩ := mem_fl p L w h2; exact ⟨List.Mem.tail _ m, a⟩
    | false =>
      have e : fl p (u :: L) = fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      rw [e] at h
      obtain ⟨m, a⟩ := mem_fl p L w h; exact ⟨List.Mem.tail _ m, a⟩

theorem nd_fl (p : Nat → Bool) : ∀ L : List Nat, nd L → nd (fl p L)
  | [], _ => trivial
  | u :: L, h => by
    cases hu : p u with
    | true =>
      have e : fl p (u :: L) = u :: fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      rw [e]; exact ⟨fun w hw => h.1 w (mem_fl p L w hw).1, nd_fl p L h.2⟩
    | false =>
      have e : fl p (u :: L) = fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      rw [e]; exact nd_fl p L h.2

theorem cntA_fl (adj : Nat → Nat → Bool) (p : Nat → Bool) (w : Nat) : ∀ L : List Nat, cntA adj w (fl p L) ≤ cntA adj w L
  | [] => Nat.le_refl _
  | u :: L => by
    have ih := cntA_fl adj p w L
    cases hu : p u with
    | true =>
      have e : fl p (u :: L) = u :: fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      rw [e]
      show cond (adj w u) 1 0 + cntA adj w (fl p L) ≤ cond (adj w u) 1 0 + cntA adj w L
      exact Nat.add_le_add_left ih _
    | false =>
      have e : fl p (u :: L) = fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      rw [e]
      exact Nat.le_trans ih (le_add_l2 _ _)

theorem len_fl (p : Nat → Bool) : ∀ L : List Nat, (fl p L).length + (fl (fun v => !p v) L).length = L.length
  | [] => rfl
  | u :: L => by
    have ih := len_fl p L
    cases hu : p u with
    | true =>
      have e1 : fl p (u :: L) = u :: fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      have e2 : fl (fun v => !p v) (u :: L) = fl (fun v => !p v) L := by
        show cond (!p u) _ _ = _; rw [hu]; rfl
      rw [e1, e2, List.length_cons, List.length_cons, ← ih]; lib_nat
    | false =>
      have e1 : fl p (u :: L) = fl p L := by show cond (p u) _ _ = _; rw [hu]; rfl
      have e2 : fl (fun v => !p v) (u :: L) = u :: fl (fun v => !p v) L := by
        show cond (!p u) _ _ = _; rw [hu]; rfl
      rw [e1, e2, List.length_cons, List.length_cons, ← ih]; lib_nat

def sumL (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | u :: L => f u + sumL f L

/-- Markov: (d + 1) times the number of entries with f > d is at most the sum of f. -/
theorem markov (f : Nat → Nat) (d : Nat) : ∀ L : List Nat,
    (d + 1) * (fl (fun v => !(Nat.ble (f v) d)) L).length ≤ sumL f L
  | [] => Nat.zero_le _
  | u :: L => by
    have ih := markov f d L
    cases hu : Nat.ble (f u) d with
    | true =>
      have e : fl (fun v => !(Nat.ble (f v) d)) (u :: L) = fl (fun v => !(Nat.ble (f v) d)) L := by
        show cond (!(Nat.ble (f u) d)) _ _ = _; rw [hu]; rfl
      rw [e]; exact Nat.le_trans ih (le_add_l2 _ _)
    | false =>
      have e : fl (fun v => !(Nat.ble (f v) d)) (u :: L) = u :: fl (fun v => !(Nat.ble (f v) d)) L := by
        show cond (!(Nat.ble (f u) d)) _ _ = _; rw [hu]; rfl
      rw [e, List.length_cons, Nat.mul_succ, Nat.add_comm]
      show d + 1 + (d + 1) * _ ≤ f u + sumL f L
      have hf : d + 1 ≤ f u := by
        cases Nat.lt_or_ge d (f u) with
        | inl hl => exact hl
        | inr hge => rw [Nat.ble_eq_true_of_le hge] at hu; exact Bool.noConfusion hu
      exact Nat.add_le_add hf ih

/-- **Averaged form: (d + 1) n <= 9 (d + 1)^2 + sum over positions of the sharing degree.** -/
theorem share_avg (n d : Nat) (C : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x C)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) :
    (d + 1) * n ≤ 9 * (d + 1) * (d + 1) + sumL (fun v => cntA (sh C) v (rng n)) (rng n) := by
  have hlow := share_L n d C h hC hS (fl (fun v => Nat.ble (cntA (sh C) v (rng n)) d) (rng n))
    (nd_fl _ _ (rng_nd n)) (fun v hv => rng_lt n v (mem_fl _ _ v hv).1)
    (fun v hv => Nat.le_trans (cntA_fl (sh C) _ v (rng n))
      (Nat.le_of_ble_eq_true (mem_fl _ _ v hv).2))
  have hhigh := markov (fun v => cntA (sh C) v (rng n)) d (rng n)
  have hl := len_fl (fun v => Nat.ble (cntA (sh C) v (rng n)) d) (rng n)
  rw [rng_len] at hl
  have e : (d + 1) * n = (d + 1) * (fl (fun v => Nat.ble (cntA (sh C) v (rng n)) d) (rng n)).length
      + (d + 1) * (fl (fun v => !(Nat.ble (cntA (sh C) v (rng n)) d)) (rng n)).length := by
    rw [← Nat.left_distrib, hl]
  rw [e]
  apply Nat.add_le_add _ hhigh
  refine Nat.le_trans (Nat.mul_le_mul_left (d + 1) hlow) (Nat.le_of_eq ?_)
  generalize d + 1 = D; lib_nat

end LibAccTop6A

#print axioms LibAccTop6A.share_L
#print axioms LibAccTop6A.fl
#print axioms LibAccTop6A.mem_fl
#print axioms LibAccTop6A.nd_fl
#print axioms LibAccTop6A.cntA_fl
#print axioms LibAccTop6A.len_fl
#print axioms LibAccTop6A.sumL
#print axioms LibAccTop6A.markov
#print axioms LibAccTop6A.share_avg

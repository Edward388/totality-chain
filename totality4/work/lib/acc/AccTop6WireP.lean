/-
  lib/acc/AccTop6WireP.lean — T46 shared library, P vs NP cell 5' (round 671). **Wire bound with parity advice.** For
  a depth-2 MOD_6 circuit whose output is a function of the MOD_6 top value and the parity of the count, computing
  bit 1 of the count, with repetition-free supports and bottom fan-in at most D: every list of positions with
  in-list sharing degree at most d has at most 10 (d + 1) entries (share_L_par), and
  (d + 1) n <= 10 (d + 1)^2 + D * wires for every d (wire_bound_par). Same proofs as AccTop6A and AccTop6Wire, with
  AccTop6CP.circ_par in place of circ_ten.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6CP
import lib.acc.AccTop6Wire
namespace LibAccTop6WireP
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (ce topsum Gate)
open LibAccTop6CP (circ_par)
open LibAccGreedyInd (cntA)
open LibAccTop6W (inS sh sh_of ndS nd mask mask_len mask_mem mask_cnt indep_pair ce_le greedy_nd rng rng_lt rng_nd rng_len)
open LibAccTop6A (fl mem_fl nd_fl cntA_fl len_fl sumL markov)
open LibAccTop6Wire (wires deg_sum sq_le)
open LibMod (md)

theorem share_L_par (n d : Nat) (C : List Gate) (h2 : Nat → Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h2 (md 6 (topsum x C)) (md 2 (cnt x)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) (L : List Nat) (hL : nd L) (hLn : ∀ v, v ∈ L → v < n)
    (hdeg : ∀ v, v ∈ L → cntA (sh C) v L ≤ d) : L.length ≤ 10 * (d + 1) := by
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
  have h11 := circ_par n C h2 hC (mask n I) (mask_len n I) hce
  rw [mask_cnt n I hndI hIlt] at h11
  rw [Nat.mul_comm 10 (d + 1)]
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (show I.length < 10 + 1 from h11)))

theorem share_avg_par (n d : Nat) (C : List Gate) (h2 : Nat → Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h2 (md 6 (topsum x C)) (md 2 (cnt x)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) :
    (d + 1) * n ≤ 10 * (d + 1) * (d + 1) + sumL (fun v => cntA (sh C) v (rng n)) (rng n) := by
  have hlow := share_L_par n d C h2 hC hS (fl (fun v => Nat.ble (cntA (sh C) v (rng n)) d) (rng n))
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

/-- **(d + 1) n <= 10 (d + 1)^2 + D * wires, output reading the top value and the count parity.** -/
theorem wire_bound_par (n d D : Nat) (C : List Gate) (h2 : Nat → Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h2 (md 6 (topsum x C)) (md 2 (cnt x)) = bit1 (cnt x))
    (hS : ∀ g, g ∈ C → ndS g.1) (hD : ∀ g, g ∈ C → g.1.length ≤ D) :
    (d + 1) * n ≤ 10 * (d + 1) * (d + 1) + D * wires C :=
  Nat.le_trans (share_avg_par n d C h2 hC hS)
    (Nat.add_le_add_left (Nat.le_trans (deg_sum n C) (sq_le D C hD)) _)

end LibAccTop6WireP

#print axioms LibAccTop6WireP.share_L_par
#print axioms LibAccTop6WireP.share_avg_par
#print axioms LibAccTop6WireP.wire_bound_par

/-
  lib/acc/AccTop6LinW.lean — T46 shared library, P vs NP cell 5' (round 687). **Wire bound with linear loss in the
  number of large gates.** Circuit Cs ++ Cb under a MOD_6 top table computing bit 1 of the count, Cs repetition-free
  with fan-in <= D, Cb arbitrary (B = |Cb| gates). With M = 28 (B + 2): lists of positions with in-list small-gate
  sharing degree <= d have at most M (d + 1) entries (lin_L), (d + 1) n <= M (d + 1)^2 + D W (lin_wire), and
  n^2 <= 4 M D W + 2 M n (top6_lin), i.e. W >= n^2 / (112 (B + 2) D) - n / (2 D).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6Lin
import lib.acc.AccTop6Final
namespace LibAccTop6LinW
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (ce topsum Gate)
open LibAccGreedyInd (cntA)
open LibAccTop6W (inS sh sh_of ndS nd mask mask_len mask_mem mask_cnt indep_pair ce_le greedy_nd rng rng_lt rng_nd rng_len)
open LibAccTop6A (fl mem_fl nd_fl cntA_fl len_fl sumL markov)
open LibAccTop6Wire (wires sq_le)
open LibAccTop6Cls (deg_sumK)
open LibAccTop6Lin (lin_mask)
open LibAccTop6 (le_cancel)
open LibMod (md)

theorem lin_L (n d : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (L : List Nat) (hL : nd L) (hLn : ∀ v, v ∈ L → v < n)
    (hdeg : ∀ v, v ∈ L → cntA (sh Cs) v L ≤ d) : L.length ≤ (d + 1) * (28 * (Cb.length + 1 + 1)) := by
  obtain ⟨I, hI, hind, hndI, hle⟩ := greedy_nd (sh Cs) d L.length L (Nat.le_refl _) hL hdeg
  have hIlt : ∀ v, v ∈ I → v < n := fun v hv => hLn v (hI v hv)
  have hpw : ∀ a b, a ∈ I → b ∈ I → a ≠ b → ∀ g, g ∈ Cs → inS a g.1 = true → inS b g.1 = true → False := by
    intro a b ha hb hab g hg hia hib
    cases indep_pair (sh Cs) I a b hind ha hb hab with
    | inl h1 => rw [sh_of Cs g a b hg hia hib] at h1; exact Bool.noConfusion h1
    | inr h1 => rw [sh_of Cs g b a hg hib hia] at h1; exact Bool.noConfusion h1
  have hce : ∀ g, g ∈ Cs → ce (mask n I) g.1 ≤ 1 := fun g hg =>
    ce_le (mask n I) I (mask_mem n I) g.1 g.1 (hS g hg)
      (fun _ hu => hu) (fun a b ha hb hab hia hib => hpw a b ha hb hab g hg hia hib)
  have hM := lin_mask Cs Cb h (mask n I) (fun x hx => hC x (by rw [hx, mask_len])) hce
  rw [mask_cnt n I hndI hIlt] at hM
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt hM))

/-- **(d + 1) n <= M (d + 1)^2 + D W, M = 28 (B + 2).** -/
theorem lin_wire (n d D : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) :
    (d + 1) * n ≤ 28 * (Cb.length + 1 + 1) * (d + 1) * (d + 1) + D * wires Cs := by
  have hlow := lin_L n d Cs Cb h hC hS (fl (fun v => Nat.ble (cntA (sh Cs) v (rng n)) d) (rng n))
    (nd_fl _ _ (rng_nd n)) (fun v hv => rng_lt n v (mem_fl _ _ v hv).1)
    (fun v hv => Nat.le_trans (cntA_fl (sh Cs) _ v (rng n)) (Nat.le_of_ble_eq_true (mem_fl _ _ v hv).2))
  have hhigh := markov (fun v => cntA (sh Cs) v (rng n)) d (rng n)
  have hl := len_fl (fun v => Nat.ble (cntA (sh Cs) v (rng n)) d) (rng n)
  rw [rng_len] at hl
  have e : (d + 1) * n = (d + 1) * (fl (fun v => Nat.ble (cntA (sh Cs) v (rng n)) d) (rng n)).length
      + (d + 1) * (fl (fun v => !(Nat.ble (cntA (sh Cs) v (rng n)) d)) (rng n)).length := by
    rw [← Nat.left_distrib, hl]
  rw [e]
  apply Nat.add_le_add _ (Nat.le_trans hhigh (Nat.le_trans (deg_sumK Cs (rng n) (rng_nd n)) (sq_le D Cs hD)))
  refine Nat.le_trans (Nat.mul_le_mul_left (d + 1) hlow) (Nat.le_of_eq ?_)
  generalize d + 1 = J; generalize 28 * (Cb.length + 1 + 1) = M; lib_nat

theorem splitM (M : Nat) (hM : 0 < M) : ∀ n : Nat, ∃ j, M * j ≤ n ∧ n < M * j + M
  | 0 => ⟨0, Nat.le_refl _, by rw [Nat.mul_zero, Nat.zero_add]; exact hM⟩
  | n + 1 => by
    obtain ⟨j, h1, h2⟩ := splitM M hM n
    cases Nat.lt_or_ge (n + 1) (M * j + M) with
    | inl hl => exact ⟨j, Nat.le_trans h1 (Nat.le_succ n), hl⟩
    | inr hg =>
      have e : n + 1 = M * j + M := Nat.le_antisymm (Nat.succ_le_of_lt h2) hg
      refine ⟨j + 1, by rw [Nat.mul_succ, e]; exact Nat.le_refl _, ?_⟩
      rw [e, Nat.mul_succ]
      exact Nat.lt_add_of_pos_right hM

theorem arithM (M j n E : Nat) (hw : j * n ≤ M * j * j + E) (h1 : 2 * M * j ≤ n) (h2 : n ≤ 2 * M * j + 2 * M) :
    n * n ≤ 4 * M * E + 2 * M * n := by
  have hq : 2 * (M * j * j) ≤ j * n := by
    have : 2 * (M * j * j) = j * (2 * M * j) := by lib_nat
    rw [this]; exact Nat.mul_le_mul_left j h1
  have hA : j * n + j * n ≤ j * n + 2 * E := by
    have h3 : 2 * (j * n) ≤ 2 * (M * j * j) + 2 * E := by
      have := Nat.mul_le_mul_left 2 hw
      rw [Nat.left_distrib] at this; exact this
    have e : j * n + j * n = 2 * (j * n) := by lib_nat
    rw [e]; exact Nat.le_trans h3 (Nat.add_le_add_right hq _)
  have hB : j * n ≤ 2 * E := le_cancel _ _ _ hA
  have hC : n * n ≤ (2 * M * j + 2 * M) * n := Nat.mul_le_mul_right n h2
  rw [show (2 * M * j + 2 * M) * n = 2 * M * (j * n) + 2 * M * n by lib_nat] at hC
  refine Nat.le_trans hC (Nat.add_le_add_right ?_ _)
  have := Nat.mul_le_mul_left (2 * M) hB
  rw [show 2 * M * (2 * E) = 4 * M * E by lib_nat] at this; exact this

/-- **n^2 <= 4 M D W + 2 M n with M = 28 (B + 2): large gates cost a linear factor.** -/
theorem top6_lin (n D : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) :
    n * n ≤ 4 * (28 * (Cb.length + 1 + 1)) * (D * wires Cs) + 2 * (28 * (Cb.length + 1 + 1)) * n := by
  have hM : 0 < 2 * (28 * (Cb.length + 1 + 1)) := by
    show 0 < 2 * (28 * (Cb.length + 1) + 28); exact Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 28 _))
  obtain ⟨j, h1, h2⟩ := splitM _ hM n
  cases j with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right n (Nat.le_of_lt h2)) (Nat.le_add_left _ _)
  | succ d =>
    exact arithM _ (d + 1) n _ (lin_wire n d D Cs Cb h hC hS hD) h1 (Nat.le_of_lt h2)

end LibAccTop6LinW

#print axioms LibAccTop6LinW.lin_L
#print axioms LibAccTop6LinW.lin_wire
#print axioms LibAccTop6LinW.splitM
#print axioms LibAccTop6LinW.arithM
#print axioms LibAccTop6LinW.top6_lin

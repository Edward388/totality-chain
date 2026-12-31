/-
  lib/acc/AccTop6Cls.lean — T46 shared library, P vs NP cell 5' (round 681). **Wire bound inside one weight class of
  the large gates.** Circuit Cs ++ Cb (small and large bottom gates) under a MOD_6 top table computing bit 1 of the
  count, supports repetition-free. Let K be a repetition-free list of positions on which every large gate has the same
  weight mod 6 (a weight class). Then every sublist of K with in-list small-gate sharing degree <= d has at most
  10 (d + 1) entries (cls_L), and if the small gates have fan-in <= D,
  (d + 1) |K| <= 10 (d + 1)^2 + D * wires Cs for every d (cls_wire). Large gates have no fan-in limit.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6BigM
import lib.acc.AccTop6WireP
namespace LibAccTop6Cls
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt)
open LibAccTop6C (ce topsum Gate)
open LibAccGreedyInd (cntA)
open LibAccTop6W (inS sh sh_of ndS nd mask mask_len mask_mem mask_cnt indep_pair ce_le greedy_nd)
open LibAccTop6A (fl mem_fl nd_fl cntA_fl len_fl sumL markov)
open LibAccTop6Wire (wires sumL_le deg_le swap sumC_le sumL_cond cntS_le sq_le)
open LibAccTop6Big (omega)
open LibAccTop6BigM (big_mask)
open LibMod (md)

theorem cls_L (n d : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (K : List Nat)
    (hK : ∀ g, g ∈ Cb → ∃ w, ∀ p, p ∈ K → md 6 (omega g.1 p) = md 6 w)
    (L : List Nat) (hLK : ∀ v, v ∈ L → v ∈ K) (hL : nd L) (hLn : ∀ v, v ∈ L → v < n)
    (hdeg : ∀ v, v ∈ L → cntA (sh Cs) v L ≤ d) : L.length ≤ 10 * (d + 1) := by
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
  have hbig : ∀ g, g ∈ Cb → ∃ w, ∀ p, LibAccTop6G.getB (mask n I) p = true → md 6 (omega g.1 p) = md 6 w := by
    intro g hg
    obtain ⟨w, hw⟩ := hK g hg
    exact ⟨w, fun p hp => hw p (hLK p (hI p (mask_mem n I p hp)))⟩
  have h11 := big_mask Cs Cb h (mask n I) (fun x hx => hC x (by rw [hx, mask_len])) hce hbig
  rw [mask_cnt n I hndI hIlt] at h11
  rw [Nat.mul_comm 10 (d + 1)]
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (show I.length < 10 + 1 from h11)))

theorem cls_avg (n d : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (K : List Nat)
    (hK : ∀ g, g ∈ Cb → ∃ w, ∀ p, p ∈ K → md 6 (omega g.1 p) = md 6 w)
    (hKn : nd K) (hKlt : ∀ v, v ∈ K → v < n) :
    (d + 1) * K.length ≤ 10 * (d + 1) * (d + 1) + sumL (fun v => cntA (sh Cs) v K) K := by
  have hlow := cls_L n d Cs Cb h hC hS K hK (fl (fun v => Nat.ble (cntA (sh Cs) v K) d) K)
    (fun v hv => (mem_fl _ _ v hv).1) (nd_fl _ _ hKn) (fun v hv => hKlt v (mem_fl _ _ v hv).1)
    (fun v hv => Nat.le_trans (cntA_fl (sh Cs) _ v K) (Nat.le_of_ble_eq_true (mem_fl _ _ v hv).2))
  have hhigh := markov (fun v => cntA (sh Cs) v K) d K
  have hl := len_fl (fun v => Nat.ble (cntA (sh Cs) v K) d) K
  have e : (d + 1) * K.length = (d + 1) * (fl (fun v => Nat.ble (cntA (sh Cs) v K) d) K).length
      + (d + 1) * (fl (fun v => !(Nat.ble (cntA (sh Cs) v K) d)) K).length := by
    rw [← Nat.left_distrib, hl]
  rw [e]
  apply Nat.add_le_add _ hhigh
  refine Nat.le_trans (Nat.mul_le_mul_left (d + 1) hlow) (Nat.le_of_eq ?_)
  generalize d + 1 = D; lib_nat

/-- Sharing degrees summed over any repetition-free list K are at most the sum of squared support sizes. -/
theorem deg_sumK (C : List Gate) (K : List Nat) (hK : nd K) :
    sumL (fun v => cntA (sh C) v K) K ≤ LibAccTop6Wire.sumC (fun g => g.1.length * g.1.length) C := by
  refine Nat.le_trans (sumL_le _ _ (fun v => deg_le C v K) K) ?_
  rw [swap (fun v g => cond (inS v g.1) (LibAccTop6Wire.cntS g.1 K) 0) C K]
  apply sumC_le; intro g
  show sumL (fun v => cond (inS v g.1) (LibAccTop6Wire.cntS g.1 K) 0) K ≤ g.1.length * g.1.length
  rw [sumL_cond]
  have hc := cntS_le g.1 K hK
  exact Nat.mul_le_mul hc hc

/-- **(d + 1) |K| <= 10 (d + 1)^2 + D * wires of the small gates, for a weight class K of the large gates.** -/
theorem cls_wire (n d D : Nat) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) (K : List Nat)
    (hK : ∀ g, g ∈ Cb → ∃ w, ∀ p, p ∈ K → md 6 (omega g.1 p) = md 6 w)
    (hKn : nd K) (hKlt : ∀ v, v ∈ K → v < n) :
    (d + 1) * K.length ≤ 10 * (d + 1) * (d + 1) + D * wires Cs :=
  Nat.le_trans (cls_avg n d Cs Cb h hC hS K hK hKn hKlt)
    (Nat.add_le_add_left (Nat.le_trans (deg_sumK Cs K hKn) (sq_le D Cs hD)) _)

end LibAccTop6Cls

#print axioms LibAccTop6Cls.cls_L
#print axioms LibAccTop6Cls.cls_avg
#print axioms LibAccTop6Cls.deg_sumK
#print axioms LibAccTop6Cls.cls_wire

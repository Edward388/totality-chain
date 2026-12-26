/-
  lib/acc/AccTop6LinRk.lean — T46 shared library, P vs NP cell 5' (round 690). **Restriction does not raise the
  number of generating forms; wire bound in terms of it.** rlist m S is the explicit list form of the gate sum
  fm (fill m z) S on the free inputs (fm_rlist). If on all inputs every large gate's sum is, mod 6, a natural
  combination of k fixed weighted sets S 0, ..., S (k-1) (hypothesis gen6 k S Cb), the same holds on every free mask,
  so lin_mask_R applies with the same k (lin_mask_gen), and n^2 <= 4 M D W + 2 M n with M = 28 (k + 2) (top6_gen).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTop6LinR
import lib.acc.AccTop6LinW
namespace LibAccTop6LinRk
set_option autoImplicit false
open LibAccB2Forms (bit1)
open LibAccEisRun (cnt lf)
open LibAccTop6L (wz)
open LibAccTop6G (getB addAt wz_add rep0 rep0_len wz_rep0 addAt_len)
open LibAccTop6C (ce fm topsum Gate fill fill_len getB_fill_f getB_fill_t rank)
open LibAccTop6LinR (csum lin_mask_R)
open LibAccTop6W (sh sh_of ndS nd mask mask_len mask_mem mask_cnt indep_pair ce_le greedy_nd rng rng_lt rng_nd rng_len inS)
open LibAccGreedyInd (cntA)
open LibAccTop6A (fl mem_fl nd_fl cntA_fl len_fl markov)
open LibAccTop6Wire (wires sq_le)
open LibAccTop6Cls (deg_sumK)
open LibAccTop6LinW (splitM arithM)
open LibMod (md)

def rlist (m : List Bool) : List (Nat × Nat) → List Nat
  | [] => rep0 (cnt m)
  | e :: S => cond (getB m e.1) (addAt (rlist m S) (rank m e.1) e.2) (rlist m S)

theorem rlist_len (m : List Bool) : ∀ S, (rlist m S).length = cnt m
  | [] => rep0_len _
  | e :: S => by
    show (cond (getB m e.1) (addAt (rlist m S) (rank m e.1) e.2) (rlist m S)).length = cnt m
    cases getB m e.1 with
    | false => exact rlist_len m S
    | true => show (addAt (rlist m S) (rank m e.1) e.2).length = cnt m; rw [addAt_len, rlist_len m S]

theorem fm_rlist (m : List Bool) : ∀ (S : List (Nat × Nat)) (z : List Bool), z.length = cnt m →
    fm (fill m z) S = wz (rlist m S) z
  | [], z, _ => (wz_rep0 _ z).symm
  | e :: S, z, hz => by
    show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S
      = wz (cond (getB m e.1) (addAt (rlist m S) (rank m e.1) e.2) (rlist m S)) z
    cases hm : getB m e.1 with
    | false =>
      rw [getB_fill_f m z e.1 hm, fm_rlist m S z hz]; exact Nat.zero_add _
    | true =>
      show cond (getB (fill m z) e.1) e.2 0 + fm (fill m z) S = wz (addAt (rlist m S) (rank m e.1) e.2) z
      rw [getB_fill_t m z e.1 hm hz, fm_rlist m S z hz, wz_add (rlist m S) z _ _ (by rw [hz, rlist_len]), Nat.add_comm]

/-- Large gates generated mod 6 by k weighted sets, on all inputs of length n. -/
def gen6 (n k : Nat) (S : Nat → List (Nat × Nat)) (Cb : List Gate) : Prop :=
  ∀ g, g ∈ Cb → ∃ c : Nat → Nat, ∀ x : List Bool, x.length = n → md 6 (fm x g.1) = md 6 (csum c (fun i => fm x (S i)) k)

theorem csum_congr (c v w : Nat → Nat) : ∀ k, (∀ i, i < k → v i = w i) → csum c v k = csum c w k
  | 0, _ => rfl
  | k + 1, h => by
    show csum c v k + c k * v k = csum c w k + c k * w k
    rw [csum_congr c v w k (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem lin_mask_gen (n k : Nat) (S : Nat → List (Nat × Nat)) (Cs Cb : List Gate) (h : Nat → Bool) (m : List Bool)
    (hm : m.length = n)
    (hC : ∀ x : List Bool, x.length = m.length → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hce : ∀ g, g ∈ Cs → ce m g.1 ≤ 1) (hG : gen6 n k S Cb) : cnt m < 28 * (k + 1 + 1) := by
  apply lin_mask_R Cs Cb h m k (fun i => LibAccTop6Lin.lfun (rlist m (S i))) hC hce
  intro g hg
  obtain ⟨c, hc⟩ := hG g hg
  refine ⟨c, fun z hz => ?_⟩
  rw [hc (fill m z) (by rw [fill_len, hm])]
  rw [csum_congr c _ _ k (fun i _ => by
    show fm (fill m z) (S i) = lf (LibAccTop6Lin.lfun (rlist m (S i))) z
    rw [fm_rlist m (S i) z hz, LibAccTop6Lin.wz_lf _ z (by rw [hz, rlist_len])])]

theorem gen_L (n d k : Nat) (S : Nat → List (Nat × Nat)) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hG : gen6 n k S Cb) (L : List Nat) (hL : nd L) (hLn : ∀ v, v ∈ L → v < n)
    (hdeg : ∀ v, v ∈ L → cntA (sh Cs) v L ≤ d) : L.length ≤ (d + 1) * (28 * (k + 1 + 1)) := by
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
  have hM := lin_mask_gen n k S Cs Cb h (mask n I) (mask_len n I) (fun x hx => hC x (by rw [hx, mask_len])) hce hG
  rw [mask_cnt n I hndI hIlt] at hM
  exact Nat.le_trans hle (Nat.mul_le_mul_left _ (Nat.le_of_lt hM))

theorem gen_wire (n d D k : Nat) (S : Nat → List (Nat × Nat)) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) (hG : gen6 n k S Cb) :
    (d + 1) * n ≤ 28 * (k + 1 + 1) * (d + 1) * (d + 1) + D * wires Cs := by
  have hlow := gen_L n d k S Cs Cb h hC hS hG (fl (fun v => Nat.ble (cntA (sh Cs) v (rng n)) d) (rng n))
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
  generalize d + 1 = J; generalize 28 * (k + 1 + 1) = M; lib_nat

/-- **n^2 <= 4 M D W + 2 M n, M = 28 (k + 2), k = number of generating forms of the large gates mod 6.** -/
theorem top6_gen (n D k : Nat) (S : Nat → List (Nat × Nat)) (Cs Cb : List Gate) (h : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → h (md 6 (topsum x (Cs ++ Cb))) = bit1 (cnt x))
    (hS : ∀ g, g ∈ Cs → ndS g.1) (hD : ∀ g, g ∈ Cs → g.1.length ≤ D) (hG : gen6 n k S Cb) :
    n * n ≤ 4 * (28 * (k + 1 + 1)) * (D * wires Cs) + 2 * (28 * (k + 1 + 1)) * n := by
  have hM : 0 < 2 * (28 * (k + 1 + 1)) := by
    show 0 < 2 * (28 * (k + 1) + 28); exact Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 28 _))
  obtain ⟨j, h1, h2⟩ := splitM _ hM n
  cases j with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at h2
    exact Nat.le_trans (Nat.mul_le_mul_right n (Nat.le_of_lt h2)) (Nat.le_add_left _ _)
  | succ d =>
    exact arithM _ (d + 1) n _ (gen_wire n d D k S Cs Cb h hC hS hD hG) h1 (Nat.le_of_lt h2)

end LibAccTop6LinRk

#print axioms LibAccTop6LinRk.rlist
#print axioms LibAccTop6LinRk.rlist_len
#print axioms LibAccTop6LinRk.fm_rlist
#print axioms LibAccTop6LinRk.gen6
#print axioms LibAccTop6LinRk.csum_congr
#print axioms LibAccTop6LinRk.lin_mask_gen
#print axioms LibAccTop6LinRk.gen_L
#print axioms LibAccTop6LinRk.gen_wire
#print axioms LibAccTop6LinRk.top6_gen

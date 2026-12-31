/-
  lib/acc/AccOneGateAnd.lean — T46 shared library (P vs NP cell 5' round 1719, base case of accg_gates). One ACC gate
  of modulus M (output a function of the weighted sum mod M and of whether the sum is 0) cannot compute the AND of
  n > M inputs (one_gate_and). A zero-sum block of the weights (LibAccZsPrefix.zs_block) gives two inputs with the same
  residue, one accepted and one rejected; so their sums differ in being 0, which forces a zero weight outside the
  block, and flipping that input changes AND but not the sum.
    in_blk, bsum_eq, blk_split, sum_flip, one_gate_and
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZsPrefix
import lib.acc.AccAndLin
import lib.acc.AccLayNorm

namespace LibAccOneGateAnd
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5Split (bI)
open LibAccW5SplitG (AccG)
open LibAccWin5 (allB allB_spec)
open LibAccBlkFun (gs_add gs_zero gs_zero_of)
open LibAccLayNorm (gs_split)

/-- t lies in the block [s, s + r). -/
def in_blk (s r t : Nat) : Bool := Nat.ble s t && Nat.blt t (s + r)

theorem bsum_eq (w : Nat → Nat) (s : Nat) : ∀ r, LibAccZsPrefix.bsum (fun u _ => w u) 0 s r = gsum (fun j => w (s + j)) r
  | 0 => rfl
  | r + 1 => by
    show LibAccZsPrefix.bsum (fun u _ => w u) 0 s r + w (s + r) = gsum (fun j => w (s + j)) r + w (s + r)
    rw [bsum_eq w s r]

theorem blt_add (a b c : Nat) (h : b < c) : Nat.blt (a + b) (a + c) = true :=
  Nat.ble_eq_true_of_le (Nat.add_lt_add_left h a)

theorem nblt (a b : Nat) (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl a)

/-- the weighted sum over the block, as a sum over all n inputs. -/
theorem blk_split (w : Nat → Nat) (s r d : Nat) :
    gsum (fun t => w t * bI (in_blk s r t)) (s + r + d) = gsum (fun j => w (s + j)) r := by
  rw [gs_split _ (s + r) d, gs_zero_of (fun j => w (s + r + j) * bI (in_blk s r (s + r + j))) d (fun j _ => by
      show w (s + r + j) * bI (Nat.ble s (s + r + j) && Nat.blt (s + r + j) (s + r)) = 0
      rw [nblt _ _ (Nat.le_add_right _ _)]
      cases Nat.ble s (s + r + j) <;> exact Nat.mul_zero _),
    Nat.add_zero, gs_split _ s r,
    gs_zero_of (fun t => w t * bI (in_blk s r t)) s (fun t ht => by
      show w t * bI (Nat.ble s t && Nat.blt t (s + r)) = 0
      have : Nat.ble s t = false := by
        cases e : Nat.ble s t with
        | false => rfl
        | true => exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true e) ht) (Nat.lt_irrefl _)
      rw [this]; exact Nat.mul_zero _), Nat.zero_add]
  exact gsum_congr _ _ r (fun j hj => by
    show w (s + j) * bI (Nat.ble s (s + j) && Nat.blt (s + j) (s + r)) = w (s + j)
    rw [Nat.ble_eq_true_of_le (Nat.le_add_right s j), blt_add s j r hj]
    exact Nat.mul_one _)

theorem term_split (a : Nat) (b : Bool) : a * bI true = a * bI (!b) + a * bI b := by
  cases b
  · show a * 1 = a * 1 + a * 0; rw [Nat.mul_zero]; rfl
  · show a * 1 = a * 0 + a * 1; rw [Nat.mul_zero, Nat.zero_add]

/-- sum with x = all ones = sum with the block removed + the block. -/
theorem sum_flip (w : Nat → Nat) (p : Nat → Bool) (n : Nat) :
    gsum (fun t => w t * bI true) n = gsum (fun t => w t * bI (!p t)) n + gsum (fun t => w t * bI (p t)) n := by
  rw [gsum_congr _ (fun t => w t * bI (!p t) + w t * bI (p t)) n (fun t _ => term_split (w t) (p t)), gs_add]

theorem allB_true : ∀ n, allB (fun _ => true) n = true
  | 0 => rfl
  | n + 1 => by show (allB (fun _ => true) n && true) = true; rw [allB_true n]; rfl

theorem allB_false (x : Nat → Bool) (n i : Nat) (hi : i < n) (hx : x i = false) : allB x n = false := by
  cases e : allB x n with
  | false => rfl
  | true => rw [allB_spec x n e i hi] at hx; exact Bool.noConfusion hx

theorem md_dvd_add (M a b : Nat) (hM : 0 < M) (h : M ∣ b) : md M (a + b) = md M a :=
  match h with
  | ⟨q, hq⟩ => by rw [hq]; exact LibMod.md_add_mul hM a q

/-- **one ACC gate cannot compute AND of more than M inputs.** -/
theorem one_gate_and (M n : Nat) (hM : 0 < M) (hn : M < n) (w : Nat → Nat) (h : Nat → Nat) (hh : AccG M h) :
    ¬ ∀ x : Nat → Bool, h (gsum (fun t => w t * bI (x t)) n) = bI (allB x n) := fun hA =>
  match hh, LibAccZsPrefix.zs_block M 1 hM (fun u _ => w u) with
  | ⟨g, hg⟩, ⟨s, r, hr, hsr, hdv⟩ => by
    have hsr' : s + r ≤ M := by
      have e : M ^ 1 = M := Nat.one_mul M
      rw [e] at hsr; exact hsr
    have hB : M ∣ gsum (fun j => w (s + j)) r := by rw [← bsum_eq]; exact hdv 0 Nat.one_pos
    have hsn : s + r < n := Nat.lt_of_le_of_lt hsr' hn
    have hn1 : n - 1 < n := Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le M) hn) Nat.one_pos
    have hlast : s + r ≤ n - 1 :=
      match Nat.le.dest hsn with
      | ⟨e, he⟩ => by
        have : n - 1 = s + r + e := by rw [← he, Nat.succ_add]; exact LibAccAkOracle.sub_right' _ 1
        rw [this]; exact Nat.le_add_right _ _
    have hs_lt : s < n := Nat.lt_of_le_of_lt (Nat.le_add_right s r) hsn
    have hs_in : in_blk s r s = true := by
      show (Nat.ble s s && Nat.blt s (s + r)) = true
      have : Nat.blt s (s + r) = true := Nat.ble_eq_true_of_le (Nat.add_le_add_left hr s)
      rw [Nat.ble_eq_true_of_le (Nat.le_refl s), this]; rfl
    have hout : in_blk s r (n - 1) = false := by
      show (Nat.ble s (n - 1) && Nat.blt (n - 1) (s + r)) = false
      rw [nblt _ _ hlast]; cases Nat.ble s (n - 1) <;> rfl
    have e1 : h (gsum (fun t => w t * bI true) n) = 1 := by
      rw [hA (fun _ => true), allB_true]; rfl
    have e2 : h (gsum (fun t => w t * bI (!in_blk s r t)) n) = 0 := by
      rw [hA (fun t => !in_blk s r t), allB_false _ n s hs_lt (by show (!in_blk s r s) = false; rw [hs_in]; rfl)]; rfl
    have e3 : h (gsum (fun t => w t * bI (!Nat.beq t (n - 1))) n) = 0 := by
      rw [hA (fun t => !Nat.beq t (n - 1)), allB_false _ n (n - 1) hn1
        (by show (!Nat.beq (n - 1) (n - 1)) = false; rw [LibAccW5Mask.beq_self]; rfl)]; rfl
    have split : gsum (fun t => w t * bI true) n =
        gsum (fun t => w t * bI (!in_blk s r t)) n + gsum (fun j => w (s + j)) r := by
      have a := sum_flip w (in_blk s r) n
      match Nat.le.dest (Nat.le_of_lt hsn) with
      | ⟨d, hd⟩ =>
        have b := blk_split w s r d
        rw [hd] at b
        rw [b] at a
        exact a
    have hmd : md M (gsum (fun t => w t * bI true) n) = md M (gsum (fun t => w t * bI (!in_blk s r t)) n) := by
      rw [split]; exact md_dvd_add M _ _ hM hB
    rw [hg] at e1 e2
    rw [hmd] at e1
    have hz2 : gsum (fun t => w t * bI (!in_blk s r t)) n = 0 := by
      cases e4 : Nat.beq (gsum (fun t => w t * bI (!in_blk s r t)) n) 0 with
      | true => exact Nat.eq_of_beq_eq_true e4
      | false =>
        cases e5 : Nat.beq (gsum (fun t => w t * bI true) n) 0 with
        | false =>
          rw [e5] at e1; rw [e4] at e2; rw [e1] at e2; exact Nat.noConfusion e2
        | true =>
          have z := Nat.eq_of_beq_eq_true e5
          rw [split] at z
          rw [(LibAccBlkFun.add0 _ _ z).1] at e4
          exact Bool.noConfusion e4
    have hw0 : w (n - 1) = 0 := by
      have z := gs_zero _ n hz2 (n - 1) hn1
      have z2 : w (n - 1) * bI (!in_blk s r (n - 1)) = w (n - 1) := by rw [hout]; exact Nat.mul_one _
      rw [← z2]; exact z
    have hS3 : gsum (fun t => w t * bI (!Nat.beq t (n - 1))) n = gsum (fun t => w t * bI true) n :=
      gsum_congr _ _ n (fun t _ => by
        cases e6 : Nat.beq t (n - 1) with
        | false => rfl
        | true =>
          show w t * bI (!true) = w t * bI true
          rw [Nat.eq_of_beq_eq_true e6, hw0]; rfl)
    rw [hS3, hg, hmd] at e3
    rw [e1] at e3
    exact Nat.noConfusion e3

end LibAccOneGateAnd

#print axioms LibAccOneGateAnd.bsum_eq
#print axioms LibAccOneGateAnd.blt_add
#print axioms LibAccOneGateAnd.nblt
#print axioms LibAccOneGateAnd.blk_split
#print axioms LibAccOneGateAnd.term_split
#print axioms LibAccOneGateAnd.sum_flip
#print axioms LibAccOneGateAnd.allB_true
#print axioms LibAccOneGateAnd.allB_false
#print axioms LibAccOneGateAnd.md_dvd_add
#print axioms LibAccOneGateAnd.one_gate_and

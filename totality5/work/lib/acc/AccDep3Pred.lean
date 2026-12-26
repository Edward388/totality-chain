import lib.acc.AccDep3Few
/-
  lib/acc/AccDep3Pred.lean — T46 shared library, P vs NP cell 5' (round 395, wall W60/depth 3: any set of bad gates).
  AccDep3Few with the bad bottom gates given by any predicate Bd (not a prefix): the bad forms are enumerated by selF
  (bad t = A (cntS Bd t) via sel_spec), so s = cntS Bd R. Every bottom gate outside Bd has at most one nonzero
  weight mod 6. Then n ≤ 6^s (K + 1) 6u and the middle wires satisfy 2KJ ≤ 8 (12 + 2Q) W_m + K when
  8 (12 + 2Q) 2^J ≤ K (dep3_pred, size_pred).
    size_pred, bad_const, dep3_pred
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Pred
open LibMod
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS selF sel_spec cnt_lt)
open LibAccDep2Sub (lnz lnz_lt lnz_spec)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccBlockMake (grp blk blk_le colsum_one colsum_zero)
open LibAccPigeonCol (cls_same)
open LibAccDep3Bot (ktf kt_lt good_h0)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm dep3_mid)
open LibAccDep3Few (Ecl Kb npos_of)

/-- bad forms enumerated. -/
def Ab (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) : Nat → Nat → Nat := fun i => ab (selF Bd R i)

def KbP (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (n u : Nat) : Nat := Kb (Ab Bd R ab) (cntS Bd R) n u

def blP (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (n u : Nat) : Nat → Nat :=
  blk (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n

def ktP (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (n u t : Nat) : Nat :=
  cond (Bd t) 0 (ktf (blP Bd R ab n u) (lnz (fun _ => true) (ab t) n))

theorem size_pred (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (n u : Nat) (hu0 : 0 < u) :
    n ≤ 6 ^ cntS Bd R * (KbP Bd R ab n u * (6 * u) + 6 * u) :=
  LibAccDep3Few.size_bound (Ab Bd R ab) (cntS Bd R) n u hu0

/-- a bad gate's form is constant mod 6 on the class. -/
theorem bad_const (Bd : Nat → Bool) (R : Nat) (ab : Nat → Nat → Nat) (n t : Nat) (hb : Bd t = true) (ht : t < R)
    (j j' : Nat) (hj : Ecl (Ab Bd R ab) (cntS Bd R) n j = true) (hj' : Ecl (Ab Bd R ab) (cntS Bd R) n j' = true) :
    md 6 (ab t j) = md 6 (ab t j') := by
  have c := cls_same (Ab Bd R ab) (cntS Bd R) (fun _ => true) _ j j' hj hj' (cntS Bd t) (cnt_lt Bd t R hb ht)
  have e : selF Bd R (cntS Bd t) = t := sel_spec Bd t hb R ht
  have c' : md 6 (ab (selF Bd R (cntS Bd t)) j) = md 6 (ab (selF Bd R (cntS Bd t)) j') := c
  rw [e] at c'
  exact c'

/-- **Depth-3 bound, bad bottom gates given by a predicate.** -/
theorem dep3_pred (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u : Nat) (ab hb wm hm : Nat → Nat → Nat) (T : Nat → Bool)
    (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (J : Nat) (hJ : 8 * (12 + 2 * Q) * 2 ^ J ≤ KbP Bd R ab n u) :
    2 * KbP Bd R ab n u * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + KbP Bd R ab n u := by
  have L0 : 0 < 6 * u := Nat.mul_pos (by decide) hu0
  cases hK : KbP Bd R ab n u with
  | zero =>
    rw [hK] at hJ
    exact absurd hJ (Nat.not_le_of_gt (Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_add_right 12 _))) (LibAccScaleSum.pow2_pos J)))
  | succ m =>
    rw [hK] at hJ
    have npos := npos_of (Ab Bd R ab) (cntS Bd R) u m n hK
    have hKle : ∀ k, k < m + 1 → k < (grp (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n).1 := by
      intro k hk; show k < KbP Bd R ab n u; rw [hK]; exact hk
    have hbl : ∀ j, blP Bd R ab n u j ≤ m + 1 := by
      intro j
      have := blk_le (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n j
      show blk (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n j ≤ m + 1
      rw [← hK]; exact this
    apply dep3_mid Q h6 n R r m ab hb wm hm T (blP Bd R ab n u) (ktP Bd R ab n u) J hJ hc
    · intro j _; exact hbl j
    · intro t _
      show cond (Bd t) 0 (ktf (blP Bd R ab n u) (lnz (fun _ => true) (ab t) n)) < m + 1
      cases Bd t
      · exact kt_lt (blP Bd R ab n u) n (m + 1) _ (fun j _ => hbl j) (Nat.succ_pos m)
          (lnz_lt (fun _ => true) (ab t) n npos)
      · exact Nat.succ_pos m
    · intro t ht k hk hne
      cases hB : Bd t
      · have e : ktP Bd R ab n u t = ktf (blP Bd R ab n u) (lnz (fun _ => true) (ab t) n) := by
          show cond (Bd t) 0 _ = _
          rw [hB]; rfl
        rw [e] at hne
        exact good_h0 (ab t) (blP Bd R ab n u) n (m + 1) _ (lnz_lt (fun _ => true) (ab t) n npos)
          (fun j hj hne' => lnz_spec (fun _ => true) (ab t) n
            (fun j1 j2 h1 h2 _ _ n1 n2 => hgood t hB ht j1 j2 h1 h2 n1 n2) j hj rfl hne') k hk hne
      · exact colsum_zero (Ecl (Ab Bd R ab) (cntS Bd R) n) u n k hu0 (hKle k hk) (ab t)
          (fun j j' _ _ hj hj' => bad_const Bd R ab n t hB ht j j' hj hj')
    · intro k hk
      show md (Q + 1) (colsum (fun _ => 1) (blk (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n) n k) = md (Q + 1) 1
      rw [colsum_one (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n k L0 (hKle k hk)]
      exact hu

end LibAccDep3Pred

#print axioms LibAccDep3Pred.size_pred
#print axioms LibAccDep3Pred.bad_const
#print axioms LibAccDep3Pred.dep3_pred

import lib.acc.AccDep3Indep
/-
  lib/acc/AccDep3Big.lean — T46 shared library, P vs NP cell 5' (round 410, wall W60/depth 3: a few arbitrary bottom
  gates plus conflict-bounded ones). The bottom gates in Bd (s = cntS Bd R of them, any fan-in) are left out of the
  conflict relation by zeroing their weights (abG). On the greedy independent set of the remaining conflicts, only
  gates in Bd can have two nonzero positions (bad_sub), so the equal-column depth-3 bound (AccDep3Sub, loss 6^s)
  applies: if every input has at most D conflicts through gates outside Bd, a depth-3 MOD_6 circuit computing MOD_q
  has some K with n ≤ (D+1) 6^s (6uK+6u) and 2KJ ≤ 8(12+2Q) W_m + K whenever 8(12+2Q) 2^J ≤ K (dep3_indepB).
    bdX_good, bad_sub, cnt_le_of, pow6_mono, dep3_indepB
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep3Big
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep3Red (mv)
open LibAccDep3Wire (Nm)
open LibAccDep3Sub (abX BdX size_sub dep3_sub)
open LibAccDep3Pred (KbP)
open LibAccIndep (GX greedy_size)
open LibAccDep3Indep (cfl no_bad)

/-- weights with the gates in Bd zeroed. -/
def abG (Bd : Nat → Bool) (ab : Nat → Nat → Nat) : Nat → Nat → Nat := fun t j => cond (Bd t) 0 (ab t j)

theorem bdX_good (Bd X : Nat → Bool) (n : Nat) (ab : Nat → Nat → Nat) (t : Nat) (h : Bd t = false) :
    BdX X n ab t = BdX X n (abG Bd ab) t := by
  show LibAccScaleSum.bad (fun j => !(Nat.beq (md 6 (ab t j)) 0)) X n
    = LibAccScaleSum.bad (fun j => !(Nat.beq (md 6 (cond (Bd t) 0 (ab t j))) 0)) X n
  rw [h]
  rfl

/-- **Only gates in Bd can be bad on the independent set.** -/
theorem bad_sub (Bd : Nat → Bool) (ab : Nat → Nat → Nat) (R n t : Nat) (ht : t < R)
    (hb : BdX (GX (cfl (abG Bd ab) R)) n ab t = true) : Bd t = true := by
  cases h : Bd t with
  | true => rfl
  | false =>
    rw [bdX_good Bd _ n ab t h, no_bad (abG Bd ab) R n t ht] at hb
    exact absurd hb (fun w => Bool.noConfusion w)

theorem cnt_le_of (P P' : Nat → Bool) : ∀ R, (∀ t, t < R → P t = true → P' t = true) → cntS P R ≤ cntS P' R
  | 0, _ => Nat.le_refl 0
  | R + 1, h => by
    show cntS P R + cond (P R) 1 0 ≤ cntS P' R + cond (P' R) 1 0
    have ih := cnt_le_of P P' R (fun t ht => h t (Nat.lt_succ_of_lt ht))
    cases hp : P R with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true => rw [h R (Nat.lt_succ_self R) hp]; exact Nat.add_le_add_right ih 1

theorem pow6_mono (a : Nat) : ∀ d, 6 ^ a ≤ 6 ^ (a + d)
  | 0 => Nat.le_refl _
  | d + 1 => Nat.le_trans (pow6_mono a d) (Nat.le_mul_of_pos_right _ (by decide))

/-- **Depth-3 bound: s arbitrary bottom gates, the rest conflict-bounded.** -/
theorem dep3_indepB (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R r u D : Nat) (ab hb wm hm : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hD : ∀ j', j' < n → gsum (fun j => cond (cfl (abG Bd ab) R j' j) 1 0) n ≤ D)
    (hc : ∀ x, T (md 6 (gsum (fun i => mv n R ab hb wm hm i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K, n ≤ (D + 1) * (6 ^ cntS Bd R * (K * (6 * u) + 6 * u)) ∧ ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K →
      2 * K * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm i)) R) r + K := by
  refine ⟨KbP (BdX (GX (cfl (abG Bd ab) R)) n ab) R (abX (GX (cfl (abG Bd ab) R)) n ab)
    (cntS (GX (cfl (abG Bd ab) R)) n) u, ?_,
    fun J hJ => dep3_sub Q h6 n R r u ab hb wm hm T (GX (cfl (abG Bd ab) R)) hu0 hu hc J hJ⟩
  have hs := size_sub (GX (cfl (abG Bd ab) R)) n R ab u hu0
  have hcnt := cnt_le_of _ Bd R (fun t ht hb => bad_sub Bd ab R n t ht hb)
  have hpow : 6 ^ cntS (BdX (GX (cfl (abG Bd ab) R)) n ab) R ≤ 6 ^ cntS Bd R :=
    match Nat.le.dest hcnt with
    | ⟨d, hd⟩ => hd ▸ pow6_mono _ d
  exact Nat.le_trans (greedy_size _ n D hD)
    (Nat.mul_le_mul_left _ (Nat.le_trans hs (Nat.mul_le_mul_right _ hpow)))

end LibAccDep3Big

#print axioms LibAccDep3Big.bdX_good
#print axioms LibAccDep3Big.bad_sub
#print axioms LibAccDep3Big.cnt_le_of
#print axioms LibAccDep3Big.pow6_mono
#print axioms LibAccDep3Big.dep3_indepB

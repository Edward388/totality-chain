import lib.acc.AccDep4Red
/-
  lib/acc/AccDep4Pred.lean — T46 shared library, P vs NP cell 5' (round 414, wall W60: depth-4 front half). The
  block construction of AccDep3Pred (blP, ktP, KbP) is taken out as blocks_pred: when the bottom gates outside Bd
  are nonzero at one position only, the blocks satisfy the four substitution hypotheses of AccDep3Red/AccDep4Red.
  dep4_pred feeds them into AccDep4Red.dep4_blocks; mv_emb/sub_circ4 restrict a depth-4 circuit to a set X of
  inputs, and dep4_sub combines both: for any X, with s' ≤ W_m1/(θ+1) and 2θW_m1 ≤ (D+1)K0,
  K0 ≤ 2 (D+1) 6^{s'} (6uK'+6u) and 2K'J ≤ 8(12+2Q) W_m2 + K', where K0 = KbP of the restricted circuit.
    blocks_pred, dep4_pred, mv_emb, sub_circ4, dep4_sub
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep4Pred
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep2Sub (lnz lnz_lt lnz_spec emb sw_emb)
open LibAccHashAvg (cX)
open LibAccBlockSub (colsum)
open LibAccBlockMake (grp blk blk_le colsum_one colsum_zero)
open LibAccDep3Bot (ktf kt_lt good_h0)
open LibAccDep3Red (mv bv)
open LibAccDep3Wire (Nm)
open LibAccDep3Few (Ecl npos_of)
open LibAccDep3Pred (Ab KbP blP ktP bad_const)
open LibAccDep3Sub (abX BdX bv_emb sub_good)
open LibAccDep4Red (m4v dep4_blocks)

/-- **The blocks of AccDep3Pred meet the substitution hypotheses.** -/
theorem blocks_pred (Q n R u m : Nat) (ab : Nat → Nat → Nat) (Bd : Nat → Bool) (hu0 : 0 < u)
    (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hK : KbP Bd R ab n u = m + 1) :
    (∀ j, j < n → blP Bd R ab n u j ≤ m + 1) ∧ (∀ t, t < R → ktP Bd R ab n u t < m + 1) ∧
    (∀ t, t < R → ∀ k, k < m + 1 → k ≠ ktP Bd R ab n u t → md 6 (colsum (ab t) (blP Bd R ab n u) n k) = 0) ∧
    (∀ k, k < m + 1 → md (Q + 1) (colsum (fun _ => 1) (blP Bd R ab n u) n k) = md (Q + 1) 1) := by
  have L0 : 0 < 6 * u := Nat.mul_pos (by decide) hu0
  have npos := npos_of (Ab Bd R ab) (cntS Bd R) u m n hK
  have hKle : ∀ k, k < m + 1 → k < (grp (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n).1 := by
    intro k hk; show k < KbP Bd R ab n u; rw [hK]; exact hk
  have hbl : ∀ j, blP Bd R ab n u j ≤ m + 1 := by
    intro j
    have := blk_le (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n j
    show blk (Ecl (Ab Bd R ab) (cntS Bd R) n) (6 * u) n j ≤ m + 1
    rw [← hK]; exact this
  refine ⟨fun j _ => hbl j, ?_, ?_, ?_⟩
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

/-- **Depth-4 bound, bad bottom gates given by a predicate.** -/
theorem dep4_pred (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R R1 r u D θ : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hgood : ∀ t, Bd t = false → t < R → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hW : 2 * (θ * gsum (fun i1 => cX (Nm (wm i1)) R) R1) ≤ (D + 1) * KbP Bd R ab n u) :
    ∃ s', (θ + 1) * s' ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 ∧
      ∃ K', KbP Bd R ab n u ≤ 2 * ((D + 1) * (6 ^ s' * (K' * (6 * u) + 6 * u))) ∧
        ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K' →
          2 * K' * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm2 i)) R1) r + K' := by
  cases hK : KbP Bd R ab n u with
  | zero =>
    refine ⟨0, Nat.zero_le _, 0, Nat.zero_le _, fun J hJ => absurd hJ (Nat.not_le_of_gt ?_)⟩
    exact Nat.mul_pos (Nat.mul_pos (by decide)
      (Nat.lt_of_lt_of_le (by decide : 0 < 12) (Nat.le_add_right 12 _))) (LibAccScaleSum.pow2_pos J)
  | succ m =>
    rw [hK] at hW
    match blocks_pred Q n R u m ab Bd hu0 hu hgood hK with
    | ⟨a, b, c, d⟩ =>
      match dep4_blocks Q h6 n R R1 r (m + 1) u D θ ab hb wm hm wm2 hm2 T (blP Bd R ab n u) (ktP Bd R ab n u)
          hu0 hu hc a b c d hW with
      | ⟨h1, K', h2, h3⟩ => exact ⟨_, h1, K', h2, h3⟩

theorem mv_emb (X : Nat → Bool) (n R : Nat) (ab hb wm hm : Nat → Nat → Nat) (i : Nat) (y : Nat → Bool) :
    mv n R ab hb wm hm i (emb X y) = mv (cntS X n) R (abX X n ab) hb wm hm i y := by
  show hm i (md 6 (gsum (fun t => wm i t * bv n ab hb t (emb X y)) R))
    = hm i (md 6 (gsum (fun t => wm i t * bv (cntS X n) (abX X n ab) hb t y) R))
  rw [gsum_congr _ (fun t => wm i t * bv (cntS X n) (abX X n ab) hb t y) R (fun t _ => by rw [bv_emb])]

theorem sub_circ4 (Q n R R1 r : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat) (T : Nat → Bool) (X : Nat → Bool)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∀ y, T (md 6 (gsum (fun i => m4v (cntS X n) R R1 (abX X n ab) hb wm hm wm2 hm2 i y) r))
      = Nat.beq (md (Q + 1) (sw (fun _ => 1) y (cntS X n))) 0 := by
  intro y
  have e : gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i (emb X y)) r
      = gsum (fun i => m4v (cntS X n) R R1 (abX X n ab) hb wm hm wm2 hm2 i y) r := by
    apply gsum_congr
    intro i _
    show hm2 i (md 6 (gsum (fun i1 => wm2 i i1 * mv n R ab hb wm hm i1 (emb X y)) R1))
      = hm2 i (md 6 (gsum (fun i1 => wm2 i i1 * mv (cntS X n) R (abX X n ab) hb wm hm i1 y) R1))
    rw [gsum_congr _ (fun i1 => wm2 i i1 * mv (cntS X n) R (abX X n ab) hb wm hm i1 y) R1
      (fun i1 _ => by rw [mv_emb])]
  rw [← e, hc (emb X y), sw_emb]

/-- **Depth-4 bound on a restriction X.** -/
theorem dep4_sub (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R R1 r u D θ : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat)
    (T : Nat → Bool) (X : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0)
    (hW : 2 * (θ * gsum (fun i1 => cX (Nm (wm i1)) R) R1) ≤ (D + 1) * KbP (BdX X n ab) R (abX X n ab) (cntS X n) u) :
    ∃ s', (θ + 1) * s' ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 ∧
      ∃ K', KbP (BdX X n ab) R (abX X n ab) (cntS X n) u ≤ 2 * ((D + 1) * (6 ^ s' * (K' * (6 * u) + 6 * u))) ∧
        ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K' →
          2 * K' * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm2 i)) R1) r + K' :=
  dep4_pred Q h6 (cntS X n) R R1 r u D θ (abX X n ab) hb wm hm wm2 hm2 T (BdX X n ab) hu0 hu
    (fun t hB _ => sub_good X n ab t hB) (sub_circ4 Q n R R1 r ab hb wm hm wm2 hm2 T X hc) hW

end LibAccDep4Pred

#print axioms LibAccDep4Pred.blocks_pred
#print axioms LibAccDep4Pred.dep4_pred
#print axioms LibAccDep4Pred.mv_emb
#print axioms LibAccDep4Pred.sub_circ4
#print axioms LibAccDep4Pred.dep4_sub

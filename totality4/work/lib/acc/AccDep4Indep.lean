import lib.acc.AccDep4Pred
import lib.acc.AccDep3Big
/-
  lib/acc/AccDep4Indep.lean — T46 shared library, P vs NP cell 5' (round 415, wall W60: the depth-4 bound). Restrict a
  depth-4 MOD_6 circuit computing MOD_q to the greedy independent set of the conflicts through the bottom gates
  outside Bd (as in AccDep3Big). dep4_indepB: if every input has at most D0 such conflicts, there is K0 with
  n ≤ (D0+1) 6^{|Bd|} (6uK0+6u), and whenever 2θW_m1 ≤ (D+1)K0 there are s' with (θ+1)s' ≤ W_m1 and K' with
  K0 ≤ 2(D+1) 6^{s'} (6uK'+6u) and 2K'J ≤ 8(12+2Q) W_m2 + K' for all J with 8(12+2Q) 2^J ≤ K'.
    dep4_indepB
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDep4Indep
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum cntS)
open LibAccHashAvg (cX)
open LibAccDep3Wire (Nm)
open LibAccDep3Pred (KbP)
open LibAccDep3Sub (abX BdX size_sub)
open LibAccIndep (GX greedy_size)
open LibAccDep3Indep (cfl)
open LibAccDep3Big (abG bad_sub cnt_le_of pow6_mono)
open LibAccDep4Red (m4v)
open LibAccDep4Pred (dep4_sub)

/-- **Depth-4 bound: s arbitrary bottom gates, the rest conflict-bounded.** -/
theorem dep4_indepB (Q : Nat) (h6 : md (Q + 1) 6 ≠ 0) (n R R1 r u D0 D θ : Nat) (ab hb wm hm wm2 hm2 : Nat → Nat → Nat)
    (T : Nat → Bool) (Bd : Nat → Bool) (hu0 : 0 < u) (hu : md (Q + 1) (6 * u) = md (Q + 1) 1)
    (hD : ∀ j', j' < n → gsum (fun j => cond (cfl (abG Bd ab) R j' j) 1 0) n ≤ D0)
    (hc : ∀ x, T (md 6 (gsum (fun i => m4v n R R1 ab hb wm hm wm2 hm2 i x) r)) = Nat.beq (md (Q + 1) (sw (fun _ => 1) x n)) 0) :
    ∃ K0, n ≤ (D0 + 1) * (6 ^ cntS Bd R * (K0 * (6 * u) + 6 * u)) ∧
      (2 * (θ * gsum (fun i1 => cX (Nm (wm i1)) R) R1) ≤ (D + 1) * K0 →
        ∃ s', (θ + 1) * s' ≤ gsum (fun i1 => cX (Nm (wm i1)) R) R1 ∧
          ∃ K', K0 ≤ 2 * ((D + 1) * (6 ^ s' * (K' * (6 * u) + 6 * u))) ∧
            ∀ J, 8 * (12 + 2 * Q) * 2 ^ J ≤ K' →
              2 * K' * J ≤ 8 * (12 + 2 * Q) * gsum (fun i => cX (Nm (wm2 i)) R1) r + K') := by
  refine ⟨KbP (BdX (GX (cfl (abG Bd ab) R)) n ab) R (abX (GX (cfl (abG Bd ab) R)) n ab)
    (cntS (GX (cfl (abG Bd ab) R)) n) u, ?_,
    fun hW => dep4_sub Q h6 n R R1 r u D θ ab hb wm hm wm2 hm2 T (GX (cfl (abG Bd ab) R)) hu0 hu hc hW⟩
  have hs := size_sub (GX (cfl (abG Bd ab) R)) n R ab u hu0
  have hcnt := cnt_le_of _ Bd R (fun t ht hb => bad_sub Bd ab R n t ht hb)
  have hpow : 6 ^ cntS (BdX (GX (cfl (abG Bd ab) R)) n ab) R ≤ 6 ^ cntS Bd R :=
    match Nat.le.dest hcnt with
    | ⟨d, hd⟩ => hd ▸ pow6_mono _ d
  exact Nat.le_trans (greedy_size _ n D0 hD)
    (Nat.mul_le_mul_left _ (Nat.le_trans hs (Nat.mul_le_mul_right _ hpow)))

end LibAccDep4Indep

#print axioms LibAccDep4Indep.dep4_indepB

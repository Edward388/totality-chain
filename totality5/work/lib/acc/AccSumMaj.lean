/-
  lib/acc/AccSumMaj.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, composite m, Beigel–Tarui order): the
  top majority over a list of seed lists, read from one nested reading of one sum. For a layered circuit Gl (layers may
  use different primes), output wire w and seed lists ss whose bounds hold (BdOK), the approximate output bits add up to
  the nested reading of the sum of the folded polynomials (sum_out with AccSumFold.sum_fold), and when more than half of
  the seed lists are good,
      majZ #ss (nest (msOf Gl Bd 1 #ss) (Σ_σ (foldB2 (layT Gl σ) Bd 1 #ss (varI w)).1 (x))) = output bit   (sum_maj).
    outsA, pairsV, sum_out      approximate output bits and their sum
    agree_good                  good seed lists give the right bit
    sum_maj                     the top majority, mixed primes, no Fermat power
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSumFold

namespace LibAccSumMaj
open LibMod LibInt LibZp LibAccMultilin LibAccBMod LibAccEvalI LibAccGateI LibAccSubstI LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDepthSeed LibAccFold2 LibAccFoldI LibAccDepthBd LibAccDepth2 LibAccDegI LibAccNormI
  LibAccFoldStep LibAccFoldA LibAccTopMajC LibAccShortSize LibAccGoodMajor LibAccFqRounds LibAccSumFold LibAccTopMaj
  LibAccTopOne LibAccGateDeg

/-- approximate output bits. -/
def outsA (v : List Bool) (Gl : GL) (w : Nat) : List (List (List (List Nat))) → List Bool
  | [] => []
  | σ :: ss => nthB (valsTA v (layT Gl σ)) w :: outsA v Gl w ss

def pairsV (w : Nat) (ss : List (List (List (List Nat)))) : List (List (List (List Nat)) × PolI) :=
  mapL (fun σ => (σ, varI w)) ss

theorem sum_out (v : List Bool) (Gl : GL) (w : Nat) : ∀ ss,
    sumZ (fun p => evalI p.2 (ptL (valsTA v (layT Gl p.1)))) (pairsV w ss) = sumI (outsA v Gl w ss)
  | [] => rfl
  | σ :: ss => by
    show evalI (varI w) (ptL (valsTA v (layT Gl σ))) + sumZ _ (pairsV w ss) = bInt (nthB (valsTA v (layT Gl σ)) w) + _
    rw [sum_out v Gl w ss, evalI_varI, bInt_vB]; rfl

theorem len_outs (v : List Bool) (Gl : GL) (w : Nat) : ∀ ss, lenB (outsA v Gl w ss) = lenS ss
  | [] => rfl
  | _ :: ss => by show lenB (outsA v Gl w ss) + 1 = lenS ss + 1; rw [len_outs v Gl w ss]

theorem norm_pairs (w : Nat) : ∀ ss, sumN (fun p => norm p.2) (pairsV w ss) = lenS ss
  | [] => rfl
  | _ :: ss => by
    show norm (varI w) + sumN (fun p => norm p.2) (pairsV w ss) = lenS ss + 1
    rw [norm_pairs w ss, norm_varI, Nat.add_comm]

theorem agree_good (v : List Bool) (Gl : GL) (hS : StatOK Gl) (w : Nat) : ∀ ss,
    goodC (fun σ => decide (badS (lbs v Gl) σ = 0)) ss ≤ agree (nthB (valsG v Gl) w) (outsA v Gl w ss)
  | [] => by cases nthB (valsG v Gl) w <;> exact Nat.le_refl 0
  | σ :: ss => by
    have ih := agree_good v Gl hS w ss
    cases hb : decide (badS (lbs v Gl) σ = 0) with
    | false =>
      show bv (decide (badS (lbs v Gl) σ = 0)) + _ ≤ _
      rw [hb]
      cases hf : nthB (valsG v Gl) w with
      | true => rw [hf] at ih; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans ih (Nat.le_add_left _ _))
      | false => rw [hf] at ih; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_trans ih (Nat.le_add_left _ _))
    | true =>
      have hG := good_of_bad v Gl σ hS (of_decide_eq_true hb)
      have e : nthB (valsTA v (layT Gl σ)) w = nthB (valsG v Gl) w := by rw [valsTA_good v _ hG, valsT_layT]
      show bv (decide (badS (lbs v Gl) σ = 0)) + _ ≤ _
      rw [hb]
      cases hf : nthB (valsG v Gl) w with
      | true =>
        rw [hf] at ih e
        show 1 + _ ≤ bv (nthB (valsTA v (layT Gl σ)) w) + agree true (outsA v Gl w ss)
        rw [e, Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq (Nat.add_comm _ 1))
      | false =>
        rw [hf] at ih e
        show 1 + _ ≤ bv (!nthB (valsTA v (layT Gl σ)) w) + agree false (outsA v Gl w ss)
        rw [e, Nat.add_comm 1]; exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq (Nat.add_comm _ 1))

/-- **The top majority from one nested reading of one sum, mixed primes.** -/
theorem sum_maj (v : List Bool) (Gl : GL) (Bd : List (Nat × Nat)) (hS : StatOK Gl) (w : Nat)
    (ss : List (List (List (List Nat)))) (hB : AllP (fun σ => BdOK (layT Gl σ) Bd) ss)
    (hmaj : lenS ss < 2 * goodC (fun σ => decide (badS (lbs v Gl) σ = 0)) ss) :
    majZ (lenS ss) (nest (msOf Gl Bd 1 (lenS ss))
      (sumZ (fun σ => evalI (foldB2 (layT Gl σ) Bd 1 (lenS ss) (varI w)).1 (ptL v)) ss)) = nthB (valsG v Gl) w := by
  have hA : AllP (fun p => BdOK (layT Gl p.1) Bd ∧ degLe 1 p.2) (pairsV w ss) :=
    allP_map _ (fun σ => (σ, varI w)) _ (fun σ h => ⟨h, degLe_varI w⟩) ss hB
  have hf := sum_fold v Gl Bd 1 (lenS ss) (pairsV w ss) hS hA (Nat.le_of_eq (norm_pairs w ss))
  rw [sum_out] at hf
  have e : sumZ (fun p => evalI (foldB2 (layT Gl p.1) Bd 1 (lenS ss) p.2).1 (ptL v)) (pairsV w ss) =
      sumZ (fun σ => evalI (foldB2 (layT Gl σ) Bd 1 (lenS ss) (varI w)).1 (ptL v)) ss := sumZ_map _ _ ss
  rw [← e, ← hf, ← len_outs v Gl w ss]
  refine maj_correct _ _ ?_
  rw [len_outs]
  exact Nat.lt_of_lt_of_le hmaj (Nat.mul_le_mul_left 2 (agree_good v Gl hS w ss))

end LibAccSumMaj

#print axioms LibAccSumMaj.sum_out
#print axioms LibAccSumMaj.len_outs
#print axioms LibAccSumMaj.norm_pairs
#print axioms LibAccSumMaj.agree_good
#print axioms LibAccSumMaj.sum_maj

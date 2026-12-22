/-
  lib/acc/AccSeedMaj.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the
  majority link. With the seeds numbered σ < S (AccListed), the sum of the seeds' approximate outputs (the quantity
  AccSeedPar2.par_value2 reads from one folded polynomial) is the count used by the Beigel–Tarui majority, and when
  more than half of the seeds are good its majority is the true circuit value.
    sumO_ofNat     a sum of 0/1 integers is the integer of the count
    sumO_cnt       Σ_{σ<S} approximate output_σ = cntP (seed count of the approximate outputs)
    seed_maj       2·#bad < #seeds ⇒ majZ (#seeds) (Σ_σ approximate output_σ) = true value of wire out
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFold2
import lib.acc.AccListed

namespace LibAccSeedMaj
open LibAccEvalI LibAccGateI LibAccDepthSeed LibAccFoldA LibAccWirePol LibAccSeedTop LibAccListed
  LibAccRSCount LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTopMajC LibAccLayerC LibAccMultilin

theorem sumO_ofNat (w : Nat → Nat → Int) (out : Nat) (g : Nat → Nat) (h : ∀ σ, w σ out = Int.ofNat (g σ)) :
    ∀ S, sumO w out S = Int.ofNat (sumI g S)
  | 0 => rfl
  | S + 1 => by
    show w S out + sumO w out S = Int.ofNat (g S + sumI g S)
    rw [h S, sumO_ofNat w out g h S]; rfl

/-- approximate output of seed s at wire out. -/
def apx (v : List Bool) (Gl : GL) (out : Nat) (s : List (List (List Nat))) : Bool := nthB (valsTA v (layT Gl s)) out

def wS (v : List Bool) (Gl : GL) (σ : Nat) : Nat → Int := ptL (valsTA v (layT Gl (nthD [] (seedL (lbs v Gl)) σ)))

theorem ptL_bv (vals : List Bool) (i : Nat) : ptL vals i = Int.ofNat (bv (nthB vals i)) := by
  rfl

/-- **The folded sum is the seed count of the approximate outputs.** -/
theorem sumO_cnt (v : List Bool) (Gl : GL) (out : Nat) :
    sumO (wS v Gl) out (seedL (lbs v Gl)).length = Int.ofNat (cntP (lbs v Gl) (fun s => bv (apx v Gl out s))) := by
  rw [sumO_ofNat (wS v Gl) out (fun σ => bv (apx v Gl out (nthD [] (seedL (lbs v Gl)) σ)))
    (fun σ => ptL_bv _ out), listed_cntP, sumL_nth []]

/-- **Majority of the seeds' approximate outputs is the circuit value.** -/
theorem seed_maj (v : List Bool) (Gl : GL) (hS : StatOK Gl) (out : Nat)
    (hbad : 2 * cntP (lbs v Gl) (badS (lbs v Gl)) < totP (lbs v Gl)) :
    majZ (totP (lbs v Gl)) (sumO (wS v Gl) out (seedL (lbs v Gl)).length) = nthB (valsG v Gl) out := by
  rw [sumO_cnt]
  refine top_maj_gen (lbs v Gl) (apx v Gl out) (nthB (valsG v Gl) out) hbad (fun σ _ h0 => ?_)
  show nthB (valsTA v (layT Gl σ)) out = _
  rw [valsTA_good v (layT Gl σ) (good_of_bad v Gl σ hS h0), valsT_layT]

end LibAccSeedMaj

#print axioms LibAccSeedMaj.sumO_ofNat
#print axioms LibAccSeedMaj.ptL_bv
#print axioms LibAccSeedMaj.sumO_cnt
#print axioms LibAccSeedMaj.seed_maj

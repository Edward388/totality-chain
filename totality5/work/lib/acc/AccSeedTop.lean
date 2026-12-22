/-
  lib/acc/AccSeedTop.lean — T46 shared library, P vs NP cell 5' (round 34, step (c') of the conversion Conv): the top
  polynomial of the side-by-side seeds (Beigel–Tarui, end of Lemma 2.5): r = Σ_{σ < S} varI (σ·W + out), the sum of the
  seeds' output gates. At the side-by-side values it is the sum of the seeds' outputs; its norm is S.
    topR, evalI_topR    value Σ_{σ < S} w σ out (sumO)
    norm_topR           norm (topR S W out) = S
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSeedPar

namespace LibAccSeedTop
open LibAccEvalI LibAccSubstI LibAccGateI LibAccSeedPar LibMod LibAccNormI

def topR (W out : Nat) : Nat → PolI
  | 0 => []
  | S + 1 => varI (S * W + out) ++ topR W out S

def sumO (w : Nat → Nat → Int) (out : Nat) : Nat → Int
  | 0 => 0
  | S + 1 => w S out + sumO w out S

theorem evalI_topR (W out : Nat) (hW : 0 < W) (ho : out < W) (w : Nat → Nat → Int) :
    ∀ S, evalI (topR W out S) (parP W w) = sumO w out S
  | 0 => rfl
  | S + 1 => by
    show evalI (varI (S * W + out) ++ topR W out S) (parP W w) = w S out + sumO w out S
    rw [evalI_app, evalI_varI, parP_enc W hW w S out ho, evalI_topR W out hW ho w S]

theorem norm_topR (W out : Nat) : ∀ S, norm (topR W out S) = S
  | 0 => rfl
  | S + 1 => by
    show norm (varI (S * W + out) ++ topR W out S) = S + 1
    rw [norm_app, norm_topR W out S]
    show (1 : Int).natAbs + 0 + S = S + 1
    rw [Nat.add_comm]; rfl

end LibAccSeedTop

#print axioms LibAccSeedTop.evalI_topR
#print axioms LibAccSeedTop.norm_topR

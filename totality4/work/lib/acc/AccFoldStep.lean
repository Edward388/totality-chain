/-
  lib/acc/AccFoldStep.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C3)): one folding step of
  Beigel–Tarui (Lemma 2.8). A top function h read on a gate-variable polynomial r of the layer below, whose gates are the
  balanced residues mod m of input polynomials Q i (each 0 or 1), equals a new top function h' z = h (z bmod m^(2^j)) read
  on one input polynomial: r with the amplified ampMN j (Q i) put for the gates, once 2 norm r < m^(2^j).
    gateV n m Q x i      the gate value bmod m (Q i (x))
    fold_step            h (r (gates at x)) = h (bmod (m^(2^j)) (substM (ampMN j ∘ Q) r at x))
    lenM_fold            its size is lenS (ampSz j ∘ lenM ∘ Q) r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubstM

namespace LibAccFoldStep
open LibInt LibAccMultilin LibAccPolyAmp LibAccModAmp LibAccBMod LibAccEvalI LibAccSubstM

theorem monI_congr {v w : Nat → Int} (h : ∀ i, v i = w i) : ∀ ms, monI v ms = monI w ms
  | [] => rfl
  | i :: is => by show v i * monI v is = w i * monI w is; rw [h i, monI_congr h is]

theorem evalI_congr {v w : Nat → Int} (h : ∀ i, v i = w i) : ∀ r, evalI r v = evalI r w
  | [] => rfl
  | (c, ms) :: r => by
    show c * monI v ms + evalI r v = c * monI w ms + evalI r w
    rw [monI_congr h ms, evalI_congr h r]

theorem lenP_congr {L K : Nat → Nat} (h : ∀ i, L i = K i) : ∀ ms, lenP L ms = lenP K ms
  | [] => rfl
  | i :: is => by show L i * lenP L is = K i * lenP K is; rw [h i, lenP_congr h is]

theorem lenS_congr {L K : Nat → Nat} (h : ∀ i, L i = K i) : ∀ r, lenS L r = lenS K r
  | [] => rfl
  | (_, ms) :: r => by
    show lenP L ms + lenS L r = lenP K ms + lenS K r
    rw [lenP_congr h ms, lenS_congr h r]

/-- gate value: balanced residue mod m of the layer polynomial Q i at input x. -/
def gateV (n m : Nat) (Q : Nat → PolM) (x i : Nat) : Int := bmod m (evalM n x (Q i))

/-- **One folding step (Beigel–Tarui Lemma 2.8).** -/
theorem fold_step {m : Nat} (hm : 0 < m) (n j : Nat) (Q : Nat → PolM)
    (h01 : ∀ x i, bmod m (evalM n x (Q i)) = 0 ∨ bmod m (evalM n x (Q i)) = 1)
    (r : List (Int × List Nat)) (hN : 2 * norm r < sqNat m j) (h : Int → Bool) (x : Nat) :
    h (evalI r (gateV n m Q x)) = h (bmod (sqNat m j) (evalM n x (substM n (fun i => ampMN n j (Q i)) r))) := by
  have e1 : evalM n x (substM n (fun i => ampMN n j (Q i)) r) = evalI r (fun i => ampN j (evalM n x (Q i))) :=
    (evalM_substM n x (fun i => ampMN n j (Q i)) r).trans (evalI_congr (fun i => evalM_ampMN n x j (Q i)) r)
  have e2 := fact27 hm j (fun i => evalM n x (Q i)) (h01 x) r hN
  rw [e1, e2]; rfl

/-- **Size of the folded polynomial.** -/
theorem lenM_fold (n j : Nat) (Q : Nat → PolM) (r : List (Int × List Nat)) :
    lenM (substM n (fun i => ampMN n j (Q i)) r) = lenS (fun i => ampSz j (lenM (Q i))) r :=
  (lenM_substM n (fun i => ampMN n j (Q i)) r).trans (lenS_congr (fun i => lenM_ampMN n j (Q i)) r)

end LibAccFoldStep

#print axioms LibAccFoldStep.evalI_congr
#print axioms LibAccFoldStep.lenS_congr
#print axioms LibAccFoldStep.fold_step
#print axioms LibAccFoldStep.lenM_fold

#print axioms LibAccFoldStep.monI_congr
#print axioms LibAccFoldStep.lenP_congr

/-
  lib/acc/AccMajSum.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B1 (C5)): the top majority of
  Beigel–Tarui Lemma 2.5 at the polynomial level. The S copies (one per fixed seed) are polynomials P_1 … P_S in the
  gate variables; their sum sumP is one polynomial, and when at the point v every copy has the exact 0/1 value of its
  output o_s, the top threshold majZ on the value of the sum is the majority of the outputs.
    sumP Ps          P_1 ++ … ++ P_S (the polynomial Σ_s P_s)
    evalI_sumP       value = Σ_s evalI P_s v
    norm_sumP        norm = Σ_s norm P_s;  norm_sumP_le: ≤ S · B when every norm is ≤ B
    degLe_sumP       degree ≤ D when every copy has degree ≤ D
    maj_poly         copies matching outputs at v, more than half right  ⇒  majZ S (evalI (sumP Ps) v) = f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTopMaj
import lib.acc.AccDegI

namespace LibAccMajSum
open LibInt LibAccMultilin LibAccEvalI LibAccGateI LibAccNormI LibAccSubstI LibAccDegI LibAccTopMaj

def sumP : List PolI → PolI
  | [] => []
  | P :: Ps => P ++ sumP Ps

def sumV (v : Nat → Int) : List PolI → Int
  | [] => 0
  | P :: Ps => evalI P v + sumV v Ps

theorem evalI_sumP (v : Nat → Int) : ∀ Ps, evalI (sumP Ps) v = sumV v Ps
  | [] => rfl
  | P :: Ps => by
    show evalI (P ++ sumP Ps) v = evalI P v + sumV v Ps
    rw [evalI_app, evalI_sumP v Ps]

def sumNorm : List PolI → Nat
  | [] => 0
  | P :: Ps => norm P + sumNorm Ps

theorem norm_sumP : ∀ Ps, norm (sumP Ps) = sumNorm Ps
  | [] => rfl
  | P :: Ps => by
    show norm (P ++ sumP Ps) = norm P + sumNorm Ps
    rw [norm_app, norm_sumP Ps]

def lenP : List PolI → Nat
  | [] => 0
  | _ :: Ps => lenP Ps + 1

/-- every copy has norm ≤ B. -/
def NormLe (B : Nat) : List PolI → Prop
  | [] => True
  | P :: Ps => norm P ≤ B ∧ NormLe B Ps

theorem norm_sumP_le (B : Nat) : ∀ Ps, NormLe B Ps → norm (sumP Ps) ≤ lenP Ps * B
  | [], _ => Nat.zero_le _
  | P :: Ps, ⟨h1, h2⟩ => by
    rw [norm_sumP]
    show norm P + sumNorm Ps ≤ (lenP Ps + 1) * B
    have e : (lenP Ps + 1) * B = B + lenP Ps * B := by generalize lenP Ps = L; lib_nat
    rw [e]
    have h := norm_sumP_le B Ps h2
    rw [norm_sumP] at h
    exact Nat.add_le_add h1 h

/-- every copy has degree ≤ D. -/
def DegAll (D : Nat) : List PolI → Prop
  | [] => True
  | P :: Ps => degLe D P ∧ DegAll D Ps

theorem degLe_sumP (D : Nat) : ∀ Ps, DegAll D Ps → degLe D (sumP Ps)
  | [], _ => trivial
  | P :: Ps, ⟨h1, h2⟩ => degLe_app P (sumP Ps) h1 (degLe_sumP D Ps h2)

/-- the copies have the exact 0/1 values of the outputs at v. -/
def Match (v : Nat → Int) : List PolI → List Bool → Prop
  | [], os => os = []
  | P :: Ps, os => match os with
    | [] => False
    | o :: os => evalI P v = bInt o ∧ Match v Ps os

theorem match_sum (v : Nat → Int) : ∀ Ps os, Match v Ps os → evalI (sumP Ps) v = sumI os
  | [], [], _ => rfl
  | [], o :: os, h => nomatch (show o :: os = [] from h)
  | _ :: _, [], h => False.elim h
  | P :: Ps, o :: os, ⟨h1, h2⟩ => by
    show evalI (P ++ sumP Ps) v = bInt o + sumI os
    rw [evalI_app, h1, match_sum v Ps os h2]

/-- **The majority of the copies, read from one polynomial.** -/
theorem maj_poly (v : Nat → Int) (Ps : List PolI) (os : List Bool) (hm : Match v Ps os) (f : Bool)
    (h : lenB os < 2 * agree f os) : majZ (lenB os) (evalI (sumP Ps) v) = f := by
  rw [match_sum v Ps os hm]; exact maj_correct f os h

end LibAccMajSum

#print axioms LibAccMajSum.evalI_sumP
#print axioms LibAccMajSum.norm_sumP
#print axioms LibAccMajSum.norm_sumP_le
#print axioms LibAccMajSum.degLe_sumP
#print axioms LibAccMajSum.match_sum
#print axioms LibAccMajSum.maj_poly

/-
  lang/G7Final — T43, cycle 388: G5 order 7 — 7 | #E_t(𝔽_p) for the Tate normal form with a point of order 7.

    steps7     the fourteen step identities (lang/G7S0, G7R1 … G7R5, G7S6) as Steps7
    g7         for E_t: y² + (1 − c)xy − by = x³ − bx², b = t³ − t², c = t² − t, with t ≠ 0, 1 and
               t³ − 8t² + 5t + 1 ≠ 0 (E_t nonsingular mod p):  1 + #{(x, y) ∈ 𝔽_p² on E_t} = 7k
  Steps 1–5 via the rescaled cores lang/G7C*, G7R* (all on the Mac); the fixed-point lemma is lang/G7Done.
  Lean 4 core only, no axioms.
-/
import lang.G7Done
import lang.G7S0
import lang.G7R1
import lang.G7R2
import lang.G7R3
import lang.G7R4
import lang.G7R5
import lang.G7S6

namespace G7LF

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum PencilClosed G4Step G4Gen G4Map G7Tate1 Pairs

variable (m : Nat)

theorem steps7 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) : Steps7 m :=
  ⟨step0x m hpr, step0l m hpr, step1x m hpr, step1l m hpr, step2x m hpr, step2l m hpr, step3x m hpr, step3l m hpr, step4x m hpr, step4l m hpr, step5x m hpr, step5l m hpr, step6x m hpr, step6l m hpr⟩

/-- **G5, order 7: 7 | #E_t(𝔽_p).** -/
theorem g7 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (ht1 : a ≠ (ring (2 * m + 1 + 1)).one)
    (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) (a))) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, 1 + sumK LibInt.intR (cnt7 m a) (pL m) = 7 * k :=
  g7t_of m hpr (steps7 m hpr) a ht0 ht1 hD

end G7LF

#print axioms G7LF.steps7
#print axioms G7LF.g7

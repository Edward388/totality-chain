/-
  lib/acc/AccFieldCost25.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F25: the SYM function FF
  of AccSymClosedMD as a stored function. The build computes three data once — the modulus list Ms (msOf, F19), the
  copy count S by prodNC (F18) and the output flag of compF (F16) — and every call is callF Ms S flag c
  (cost |Ms| + 2, F17). FF_stored: FF n R ps fac f kd B Lm Fs c = callF Ms S flag c with S = (prodNC …).1, so the
  build never lists PF.
    callF, FF_call, FF_stored
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost24

namespace LibAccFieldCost25
open Found.Pnp815 LibAccTimedSlots LibAccPrimeList LibAccToLC LibAccTopMajC LibAccSumFold LibAccDepthSeed LibAccLayerC
  LibAccTopMaj LibAccProdBad LibAccMixedField LibAccSymClosedMD LibAccDepthBd LibAccFieldCost18 LibAccMajFinal LibAccToLCGL

/-- one call of the stored SYM function. -/
def callF (Ms : List Nat) (S : Nat) (fl : Bool) (c : Nat) : Bool := xb (majZ S (nest Ms (Int.ofNat c))) fl

theorem FF_call (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) (c : Nat) :
    FF n R ps fac f kd B Lm Fs c =
      callF (msOf (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
        (LibAccTopOne.lenS (PF n R ps fac f kd B Lm Fs)))
        (LibAccTopOne.lenS (PF n R ps fac f kd B Lm Fs)) (compF R ps fac f n).2.2 c := rfl

/-- **The SYM function with the copy count computed by prodNC.** -/
theorem FF_stored (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (kd B Lm : Nat)
    (Fs : Nat → List (List (List Nat))) (c : Nat) :
    FF n R ps fac f kd B Lm Fs c =
      callF (msOf (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))
        (bdOf (maxEF fac f) (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1))) 1
        (prodNC (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))).1)
        (prodNC (vecsOf Fs (glOf (toSlots n R ps fac f) R ps kd B (tF n R ps fac f Lm) (Lm + 1)))).1
        (compF R ps fac f n).2.2 c := by
  rw [FF_call, prodNC_val]
  rfl

end LibAccFieldCost25

#print axioms LibAccFieldCost25.FF_call
#print axioms LibAccFieldCost25.FF_stored

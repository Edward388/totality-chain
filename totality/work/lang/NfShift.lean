/-
  lang/NfShift — T51 / G4 (b1) at all n, (pp2) step (r4) of the Hensel count, over ℕ (the form of lang/CMult.nf):
    nf_shift   (a + M s)² + (a + M s)(b + M t) + 3 (b + M t)² + 1
                 = (a² + ab + 3b² + 1) + M (s (2a + b) + t (a + 6b)) + M · M (s² + s t + 3 t²)
  (lang/Hensel11.taylor is the same expansion over ℤ.)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi

namespace NfShift

theorem nf_shift (a b s t M : Nat) :
    (a + M * s) * (a + M * s) + (a + M * s) * (b + M * t) + 3 * ((b + M * t) * (b + M * t)) + 1
      = (a * a + a * b + 3 * (b * b) + 1) + M * (s * (2 * a + b) + t * (a + 6 * b))
        + M * M * (s * s + s * t + 3 * (t * t)) := by
  lib_nat

end NfShift

#print axioms NfShift.nf_shift

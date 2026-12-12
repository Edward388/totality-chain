/-
  lib/CMRecip.lean — T46 shared library (G2285, for agent1 T48 (splitting in ℚ(√−d)) ): the splitting test of
  lib/CMCurves (−d is a square mod p: splitB) agrees with the character used in lib/CMRepCount (p is a square mod d:
  chiL), i.e. (−d/p) = (p/d) for prime d ≡ 3 (mod 4) — quadratic reciprocity with the supplement for −1, computed
  for the six class-number-one d and all odd primes p < 200, p ≠ d.
  Lean 4 core only, decided, no axioms.
-/
import lib.CMRepCount

namespace LibCMRecip
open LibCMCurves LibCMRepCount

def oddPrimes200 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]

def recipOK (d : Nat) : Bool :=
  (oddPrimes200.filter (fun p => !(decide (p = d)))).all (fun p => splitB d p == decide (chiL d p = 1))

/-- **(−d/p) = (p/d)** for d = 7, 11, 19, 43, 67, 163 and odd primes p < 200. -/
theorem recip_all : recipOK 7 = true ∧ recipOK 11 = true ∧ recipOK 19 = true ∧ recipOK 43 = true ∧
    recipOK 67 = true ∧ recipOK 163 = true := by decide +kernel

end LibCMRecip

#print axioms LibCMRecip.recip_all

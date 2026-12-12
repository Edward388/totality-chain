/-
  lib/Ad23.lean — T46 shared library (G2298, for agent1 T49 (adjoint / Sym² lifts) ): the adjoint of the S₃ Artin
  representation of x³ − x − 1.  With a_p = #roots − 1 (the trace, lib/Cubic23) and χ(p) = (p/23) (the determinant),
      tr ad(Frob_p) = a_p²·χ(p) − 1 = χ(p) + a_p,
  i.e. ad ρ = sign ⊕ ρ for S₃ (values 3, −1, 0 on identity, transpositions, 3-cycles), checked for all primes
  p < 200, p ≠ 23.  Also the determinant identity χ(p) = −1 ↔ exactly one root (transpositions), as a Bool table.
  Lean 4 core only, decided, no axioms.
-/
import lib.Cubic23

namespace LibAd23
open LibCubic23 LibCMRepCount

def ap (p : Nat) : Int := nroots p - 1

def adOK (p : Nat) : Bool :=
  decide (ap p * ap p * chiL 23 p - 1 = chiL 23 p + ap p) && (decide (chiL 23 p = -1) == decide (nroots p = 1))

/-- **ad ρ = sign ⊕ ρ** on Frobenius classes, p < 200, p ≠ 23. -/
theorem ad_all : primes200.all adOK = true := by decide +kernel

end LibAd23

#print axioms LibAd23.ad_all

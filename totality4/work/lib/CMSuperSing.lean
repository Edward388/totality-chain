/-
  lib/CMSuperSing.lean — T46 shared library (G2282, for agent1 T48 and agent2): at a prime p inert in the CM field the
  curve is supersingular, aₚ = 0 (lib/CMCurves), so the Frobenius roots are ±√−p and #E(𝔽_{p²}) = p² + 1 + 2p = (p + 1)²
  (lib/FrobSum: s₂ = a² − 2p = −2p).  Checked by counting over the residue model 𝔽_p[s], s² = d' + e·s
  (lib/Pts11aSq), now for a general Weierstrass curve (a₁, a₃ terms):
    49a  (ℚ(√−7)):   p = 3, 5 inert:  #E(𝔽₉) = 16, #E(𝔽₂₅) = 36
    121b (ℚ(√−11)):  p = 2, 7 inert:  #E(𝔽₄) = 9,  #E(𝔽₄₉) = 64
  and, for contrast, split primes of 49a: #E(𝔽_{p²}) = p² + 1 − (aₚ² − 2p) at p = 2, 11 (8 and 128).
  Lean 4 core only, decided, no axioms.
-/
import lib.Pts11aSq
import lib.CMCurves

namespace LibCMSuperSing
open LibPts11aSq LibCMCurves LibQuat11Points

def nm (p : Nat) (a : Int) : Nat := (a % (p : Int)).toNat

def rhsW (c : W) (p d e : Nat) (x : Nat × Nat) : Nat × Nat :=
  let x2 := mulQ p d e x x
  addQ p (addQ p (addQ p (mulQ p d e x2 x) (scQ p (nm p c.a2) x2)) (scQ p (nm p c.a4) x)) (nm p c.a6, 0)

def lhsW (c : W) (p d e : Nat) (x y : Nat × Nat) : Nat × Nat :=
  addQ p (addQ p (mulQ p d e y y) (scQ p (nm p c.a1) (mulQ p d e x y))) (scQ p (nm p c.a3) y)

def ptsSqW (c : W) (p d e : Nat) : Nat :=
  1 + ((elts p).map (fun x => ((elts p).filter (fun y => decide (lhsW c p d e x y = rhsW c p d e x))).length)).foldr (· + ·) 0

/-- **#E(𝔽_{p²}) = (p + 1)² at inert primes** (supersingular, aₚ = 0). -/
theorem supersing : ptsSqW c7 3 2 0 = 16 ∧ ptsSqW c7 5 2 0 = 36 ∧ ptsSqW c11 2 1 1 = 9 ∧ ptsSqW c11 7 3 0 = 64 ∧
    apW c7 3 = 0 ∧ apW c7 5 = 0 ∧ apW c11 2 = 0 ∧ apW c11 7 = 0 := by decide +kernel

/-- **split primes of 49a**: #E(𝔽_{p²}) = p² + 1 − (aₚ² − 2p) for p = 2, 11 (aₚ = 1, 4): 8 and 128 points. -/
theorem split_sq : ptsSqW c7 2 1 1 = 8 ∧ ptsSqW c7 11 2 0 = 128 ∧
    ((ptsSqW c7 2 1 1 : Nat) : Int) = 5 - (apW c7 2 * apW c7 2 - 4) ∧
    ((ptsSqW c7 11 2 0 : Nat) : Int) = 122 - (apW c7 11 * apW c7 11 - 22) := by decide +kernel

end LibCMSuperSing

#print axioms LibCMSuperSing.supersing
#print axioms LibCMSuperSing.split_sq

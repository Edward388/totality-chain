/-
  lang/Euc7Form — T49 (ℓ = 7, Euclid step 1): **three-term arithmetic–geometric mean on the real cubic ring ℤ[η]**,
  η = ζ_7 + ζ_7⁻¹, η³ = −η² + 2η + 1, σ(η) = η² − 2, basis 1, η, η² (computed in data/t49/euc7_form_gen.py).
  For u = a + bη + cη²:
    Tr7, N7        trace 3a − b + 5c and norm u·σ(u)·σ²(u)
    W2, UW2        tr(w²) and tr(u·w²) for w = σ(u) − σ²(u)
    amgm7          2·Tr³ − 54·N = Tr·tr(w²) + 6·tr(u·w²)   (so Tr³ ≥ 27N once tr(u·w²) ≥ 0 and Tr ≥ 0)
    w2_sq          tr(w²) = 7((b − c)² + b² + c²)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Euc7Form

def Tr7 (a b c : Int) : Int := 3 * a - b + 5 * c

def N7 (a b c : Int) : Int := (1) * c*c*c + (-2) * b*c*c + (-1) * b*b*c + (1) * b*b*b + (6) * a*c*c + (-1) * a*b*c
  + (-2) * a*b*b + (5) * a*a*c + (-1) * a*a*b + (1) * a*a*a

def W2 (b c : Int) : Int := (14) * c*c + (-14) * b*c + (14) * b*b

def UW2 (a b c : Int) : Int := (21) * c*c*c + (7) * b*c*c + (-7) * b*b*b + (14) * a*c*c + (-14) * a*b*c + (14) * a*b*b

theorem amgm7 (a b c : Int) :
    2 * (Tr7 a b c * Tr7 a b c * Tr7 a b c) - 54 * N7 a b c = Tr7 a b c * W2 b c + 6 * UW2 a b c := by
  unfold Tr7 N7 W2 UW2
  lib_int

theorem w2_sq (b c : Int) : W2 b c = 7 * ((b - c) * (b - c) + b * b + c * c) := by
  unfold W2
  lib_int

end Euc7Form

#print axioms Euc7Form.Tr7
#print axioms Euc7Form.N7
#print axioms Euc7Form.W2
#print axioms Euc7Form.UW2
#print axioms Euc7Form.amgm7
#print axioms Euc7Form.w2_sq

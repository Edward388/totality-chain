/-
  lang/Euc5Form — T49 (general α at ℓ = 5, step 1): **the norm and trace forms of ℤ[ζ_5]** in the basis 1, ζ, ζ², ζ³:
    N5        N(a + bζ + cζ² + dζ³), the quartic norm form (computed in data/t49/euc5_forms.py)
    T5, R5    T = |σ_1|² + |σ_2|² = 2Σa² − Σ_{i<j} a_i a_j,  R = (|σ_1|² − |σ_2|²)/√5
    n5_ident  T² − 4N = 5R², so 4N ≤ T²
    t5_pairs  2T = Σ_{i<j} (y_i − y_j)² over the five points (a, b, c, d, 0)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Euc5Form

def N5 (a b c d : Int) : Int := (1) * d*d*d*d + (-1) * c*d*d*d + (1) * c*c*d*d + (-1) * c*c*c*d + (1) * c*c*c*c + (-1) * b*d*d*d + (2) * b*c*d*d + (-3) * b*c*c*d + (-1) * b*c*c*c + (1) * b*b*d*d + (2) * b*b*c*d + (1) * b*b*c*c + (-1) * b*b*b*d + (-1) * b*b*b*c + (1) * b*b*b*b + (-1) * a*d*d*d + (2) * a*c*d*d + (2) * a*c*c*d + (-1) * a*c*c*c + (-3) * a*b*d*d + (-1) * a*b*c*d + (2) * a*b*c*c + (2) * a*b*b*d + (-3) * a*b*b*c + (-1) * a*b*b*b + (1) * a*a*d*d + (-3) * a*a*c*d + (1) * a*a*c*c + (2) * a*a*b*d + (2) * a*a*b*c + (1) * a*a*b*b + (-1) * a*a*a*d + (-1) * a*a*a*c + (-1) * a*a*a*b + (1) * a*a*a*a

def T5 (a b c d : Int) : Int := 2 * (a * a + b * b + c * c + d * d) - (a * b + a * c + a * d + b * c + b * d + c * d)

def R5 (a b c d : Int) : Int := a * c + a * d + b * d - a * b - b * c - c * d

theorem n5_ident (a b c d : Int) : T5 a b c d * T5 a b c d - 4 * N5 a b c d = 5 * (R5 a b c d * R5 a b c d) := by
  unfold T5 N5 R5
  lib_int

theorem t5_pairs (a b c d : Int) : 2 * T5 a b c d
    = (a - b) * (a - b) + (a - c) * (a - c) + (a - d) * (a - d) + a * a + (b - c) * (b - c) + (b - d) * (b - d) + b * b
      + (c - d) * (c - d) + c * c + d * d := by
  unfold T5
  lib_int

end Euc5Form

#print axioms Euc5Form.N5
#print axioms Euc5Form.T5
#print axioms Euc5Form.R5
#print axioms Euc5Form.n5_ident
#print axioms Euc5Form.t5_pairs

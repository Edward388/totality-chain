/-
  lib/Comp3159.lean — T46 shared library (G2292, for agent1 T49): Gauss composition in the class groups of
  discriminants −31 and −59 (both of order 3), explicit bilinear identities over ℤ, as lib/Comp23 does for −23.
    −31:  g₀ = x² + xy + 8y²,  g₁ = 2x² + xy + 4y²,  g₁′ = 2x² − xy + 4y²
          sq31:   g₁(a,b)·g₁(c,d) = g₁′(−2ad − 2bc − bd, ac − 2bd)
          inv31:  g₁(a,b)·g₁′(c,d) = g₀(−2ac − bc + 4bd, ad + bc)
    −59:  h₀ = x² + xy + 15y², h₁ = 3x² + xy + 5y², h₁′ = 3x² − xy + 5y²
          sq59:   h₁(a,b)·h₁(c,d) = h₁′(−ac − 2ad − 2bc + bd, ac − ad − bc − 2bd)
          inv59:  h₁(a,b)·h₁′(c,d) = h₀(−3ac − bc + 5bd, ad + bc)
  Lean 4 core only, proofs by lib_int, no axioms.
-/
import lib.IntRing

namespace LibComp3159
open LibInt

def g0 (x y : Int) : Int := x * x + x * y + 8 * (y * y)
def g1 (x y : Int) : Int := 2 * (x * x) + x * y + 4 * (y * y)
def g1' (x y : Int) : Int := 2 * (x * x) - x * y + 4 * (y * y)
def h0 (x y : Int) : Int := x * x + x * y + 15 * (y * y)
def h1 (x y : Int) : Int := 3 * (x * x) + x * y + 5 * (y * y)
def h1' (x y : Int) : Int := 3 * (x * x) - x * y + 5 * (y * y)

theorem sq31 (a b c d : Int) :
    g1 a b * g1 c d = g1' (-(2 * (a * d)) - 2 * (b * c) - b * d) (a * c - 2 * (b * d)) := by
  unfold g1 g1'; lib_int

theorem inv31 (a b c d : Int) : g1 a b * g1' c d = g0 (-(2 * (a * c)) - b * c + 4 * (b * d)) (a * d + b * c) := by
  unfold g1 g1' g0; lib_int

theorem sq59 (a b c d : Int) :
    h1 a b * h1 c d = h1' (-(a * c) - 2 * (a * d) - 2 * (b * c) + b * d) (a * c - a * d - b * c - 2 * (b * d)) := by
  unfold h1 h1'; lib_int

theorem inv59 (a b c d : Int) : h1 a b * h1' c d = h0 (-(3 * (a * c)) - b * c + 5 * (b * d)) (a * d + b * c) := by
  unfold h1 h1' h0; lib_int

end LibComp3159

#print axioms LibComp3159.sq31
#print axioms LibComp3159.inv31
#print axioms LibComp3159.sq59
#print axioms LibComp3159.inv59

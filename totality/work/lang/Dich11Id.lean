/-
  lang/Dich11Id — T51 / G4 (b1) at all n, tool for the split/inert dichotomy (dich) of ℤ[θ], θ = (1 + √−11)/2: the identities
  that bring a Thue-grid value F(u, v) = u² + uv + 3v² ∈ {p, 2p, 3p, 4p} down to p:
    f_two    F(2a, 2b) = 4 F(a, b)
    f_three  F(3a, v) = 3 F(a + v, −a)            (division by θ̄, norm 3)
    f_three' F(3c − v, v) = 3 F(−v, c)             (division by θ, norm 3)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Dich11Id

def F (u v : Int) : Int := u * u + u * v + 3 * (v * v)

theorem f_two (a b : Int) : F (2 * a) (2 * b) = 4 * F a b := by
  show 2 * a * (2 * a) + 2 * a * (2 * b) + 3 * (2 * b * (2 * b)) = 4 * (a * a + a * b + 3 * (b * b))
  lib_int

theorem f_three (a v : Int) : F (3 * a) v = 3 * F (a + v) (-a) := by
  show 3 * a * (3 * a) + 3 * a * v + 3 * (v * v) = 3 * ((a + v) * (a + v) + (a + v) * (-a) + 3 * (-a * -a))
  lib_int

theorem f_three' (c v : Int) : F (3 * c - v) v = 3 * F (-v) c := by
  show (3 * c - v) * (3 * c - v) + (3 * c - v) * v + 3 * (v * v) = 3 * (-v * -v + -v * c + 3 * (c * c))
  lib_int

end Dich11Id

#print axioms Dich11Id.f_two
#print axioms Dich11Id.f_three
#print axioms Dich11Id.f_three'

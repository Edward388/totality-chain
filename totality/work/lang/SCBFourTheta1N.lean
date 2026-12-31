/-
  lang/SCBFourTheta1N — SC_MAP step S11-B6, Fourier route, path 1 (g = 1): the table th2 of theta^2 on the exterior
  model of E × Ê (theta = x x' + y y', lang/SCBFourTheta1). The generated modules lang/gen/theta1n/SCBFourTheta1S0–S3
  prove thC · thC = th2 and SCBFourTheta1C0–C3 prove thC · th2 = 0, i.e. theta^3 = 0: exp theta = 1 + theta + theta^2/2
  is an exact polynomial in theta (generator work/data/sc/theta1n_gen.py).
  Lean 4 core plus lang/SCBFourTheta1; definitions only, no axioms.
-/
import lang.SCBFourTheta1

namespace SCBFourTheta1N

open DetChain LibRing SCBExtMul SCBFourExp1 SCBFourTheta1

section
variable {R : Type} (K : CRing R)

/-- theta^2 on E × Ê. -/
def th2 : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.zero
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.zero
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => (K.neg (K.add K.one K.one))
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

end

end SCBFourTheta1N

#print axioms SCBFourTheta1N.th2

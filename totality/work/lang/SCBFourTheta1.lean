/-
  lang/SCBFourTheta1 — SC_MAP step S11-B6, Fourier route, path 1 (theta = c_1 of the Poincare bundle): the g = 1
  definitions for the statement exp theta = 1 + theta + theta^2 / 2 on the exterior model of E × Ê (digit lists [b, c],
  the E digit first, Koszul product bmS of lang/SCBExtMul):
    uC       the unit class (coefficient 1 at [0, 0])
    thC      theta = x x' + y y' (coefficient 1 at [1, 1] and [2, 2])
    ind      the digit test [x = y]
    mt, mrow, mul2 the Koszul product of two classes: (Z · W)[b, c] = Σ [pr b1 b2 = b][pr c1 c2 = c] bmS [b1, c1] [b2, c2] Z W
  The identities 2 expT = 2 uC + 2 thC + thC · thC (lang/SCBFourExp1.expT the coefficients of exp theta) are in the
  generated modules lang/gen/theta1/SCBFourTheta1T0–T3 (generator work/data/sc/theta1_gen.py). With them exp theta is a
  polynomial in theta, so its algebraicity (FourAlg, g = 1) reduces to that of the divisor class theta.
  Lean 4 core plus lang/SCBFourExp1; definitions only, no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourTheta1

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- the unit class of E × Ê. -/
def uC : Nat → Nat → R
  | 0, 0 => K.one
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
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- theta = x x' + y y'. -/
def thC : Nat → Nat → R
  | 0, 0 => K.zero
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.one
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.one
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.zero
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- the test [x = y] on digits. -/
def ind : Nat → Nat → R
  | 0, 0 => K.one
  | 0, 1 => K.zero
  | 0, 2 => K.zero
  | 0, 3 => K.zero
  | 0, _ + 4 => K.zero
  | 1, 0 => K.zero
  | 1, 1 => K.one
  | 1, 2 => K.zero
  | 1, 3 => K.zero
  | 1, _ + 4 => K.zero
  | 2, 0 => K.zero
  | 2, 1 => K.zero
  | 2, 2 => K.one
  | 2, 3 => K.zero
  | 2, _ + 4 => K.zero
  | 3, 0 => K.zero
  | 3, 1 => K.zero
  | 3, 2 => K.zero
  | 3, 3 => K.one
  | 3, _ + 4 => K.zero
  | _ + 4, _ => K.zero

/-- one term of the Koszul product (Z · W)[b, c]. -/
def mt (Z W : Nat → Nat → R) (b c b1 c1 b2 c2 : Nat) : R :=
  K.mul (K.mul (K.mul (ind K (pr b1 b2) b) (ind K (pr c1 c2) c)) (bmS K [b1, c1] [b2, c2])) (K.mul (Z b1 c1) (W b2 c2))

/-- the terms of (Z · W)[b, c] with first factor at [b1, c1]. -/
def mrow (Z W : Nat → Nat → R) (b c b1 c1 : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (mt K Z W b c b1 c1 0 0) (mt K Z W b c b1 c1 0 1)) (mt K Z W b c b1 c1 0 2)) (mt K Z W b c b1 c1 0 3)) (mt K Z W b c b1 c1 1 0)) (mt K Z W b c b1 c1 1 1)) (mt K Z W b c b1 c1 1 2)) (mt K Z W b c b1 c1 1 3)) (mt K Z W b c b1 c1 2 0)) (mt K Z W b c b1 c1 2 1)) (mt K Z W b c b1 c1 2 2)) (mt K Z W b c b1 c1 2 3)) (mt K Z W b c b1 c1 3 0)) (mt K Z W b c b1 c1 3 1)) (mt K Z W b c b1 c1 3 2)) (mt K Z W b c b1 c1 3 3))

/-- the Koszul product of two classes on E × Ê. -/
def mul2 (Z W : Nat → Nat → R) (b c : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (mrow K Z W b c 0 0) (mrow K Z W b c 0 1)) (mrow K Z W b c 0 2)) (mrow K Z W b c 0 3)) (mrow K Z W b c 1 0)) (mrow K Z W b c 1 1)) (mrow K Z W b c 1 2)) (mrow K Z W b c 1 3)) (mrow K Z W b c 2 0)) (mrow K Z W b c 2 1)) (mrow K Z W b c 2 2)) (mrow K Z W b c 2 3)) (mrow K Z W b c 3 0)) (mrow K Z W b c 3 1)) (mrow K Z W b c 3 2)) (mrow K Z W b c 3 3))

end

end SCBFourTheta1

#print axioms SCBFourTheta1.uC
#print axioms SCBFourTheta1.thC
#print axioms SCBFourTheta1.ind
#print axioms SCBFourTheta1.mt
#print axioms SCBFourTheta1.mrow
#print axioms SCBFourTheta1.mul2

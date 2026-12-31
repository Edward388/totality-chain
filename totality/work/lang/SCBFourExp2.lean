/-
  lang/SCBFourExp2 — SC_MAP step S11-B6, Fourier route, the g = 2 case of FourExpG (work/open/SCBFourExp.lean).
  On the exterior model of A × Â with A = E_1 × E_2 (digit lists [a_1, a_2, c_1, c_2]: the A block first, Koszul
  product bmS of lang/SCBExtMul), θ = θ_1 + θ_2 and exp θ = exp θ_1 · exp θ_2 has the coefficients
      expG(b_1, b_2, c_1, c_2) = (−1)^(deg c_1 · deg b_2) expT(b_1, c_1) expT(b_2, c_2)               (expG)
  and kun_b1b2 checks this Künneth factorisation against the product e_[b1,0,b1,0] · e_[0,b2,0,b2] (16 lemmas).
  The correspondence action is corr2 (push-forward = the coefficient of the top class of the A block, is3 on both
  digits); its table, e_(a1,a2) ↦ (−1)^(a1 + a2) e'_(φ a1, φ a2) with φ = 0 ↔ 3, 1 ↦ 2, 2 ↦ 1, is proved in the
  generated modules lang/gen/four2/SCBFourExp2T0–T3 (64 entries each; generator work/data/sc/four2_gen.py).
    expG, tm2, corr2, kun_00, …, kun_33
  Lean 4 core plus lang/SCBFourExp1; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBFourExp1

namespace SCBFourExp2

open DetChain LibRing SCBExtMul SCBFourExp1

section
variable {R : Type} (K : CRing R)

/-- the coefficients of exp θ = exp θ_1 · exp θ_2 on [b1, b2, c1, c2]. -/
def expG (b1 b2 c1 c2 : Nat) : R := K.mul (par K (dgd c1 * dgd b2)) (K.mul (expT K b1 c1) (expT K b2 c2))

/-- one term of p2_*(p1^* e_(a1,a2) · Z) at [b1, b2, c1, c2]. -/
def tm2 (Z : Nat → Nat → Nat → Nat → R) (a1 a2 b1 b2 c1 c2 : Nat) : R :=
  K.mul (K.mul (K.mul (is3 K (pr a1 b1)) (is3 K (pr a2 b2))) (bmS K [a1, a2, 0, 0] [b1, b2, c1, c2])) (Z b1 b2 c1 c2)

/-- the action of the correspondence Z on e_(a1,a2), coefficient of e'_(c1,c2). -/
def corr2 (Z : Nat → Nat → Nat → Nat → R) (a1 a2 c1 c2 : Nat) : R :=
  (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (tm2 K Z a1 a2 0 0 c1 c2) (tm2 K Z a1 a2 0 1 c1 c2)) (tm2 K Z a1 a2 0 2 c1 c2)) (tm2 K Z a1 a2 0 3 c1 c2)) (tm2 K Z a1 a2 1 0 c1 c2)) (tm2 K Z a1 a2 1 1 c1 c2)) (tm2 K Z a1 a2 1 2 c1 c2)) (tm2 K Z a1 a2 1 3 c1 c2)) (tm2 K Z a1 a2 2 0 c1 c2)) (tm2 K Z a1 a2 2 1 c1 c2)) (tm2 K Z a1 a2 2 2 c1 c2)) (tm2 K Z a1 a2 2 3 c1 c2)) (tm2 K Z a1 a2 3 0 c1 c2)) (tm2 K Z a1 a2 3 1 c1 c2)) (tm2 K Z a1 a2 3 2 c1 c2)) (tm2 K Z a1 a2 3 3 c1 c2))

/-- Künneth: exp θ_1 · exp θ_2 at [0, 0, 0, 0]. -/
theorem kun_00 : K.mul (bmS K [0, 0, 0, 0] [0, 0, 0, 0]) (K.mul (expT K 0 0) (expT K 0 0)) = expG K 0 0 0 0 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul K.one (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [0, 1, 0, 1]. -/
theorem kun_01 : K.mul (bmS K [0, 0, 0, 0] [0, 1, 0, 1]) (K.mul (expT K 0 0) (expT K 1 1)) = expG K 0 1 0 1 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul K.one (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [0, 2, 0, 2]. -/
theorem kun_02 : K.mul (bmS K [0, 0, 0, 0] [0, 2, 0, 2]) (K.mul (expT K 0 0) (expT K 2 2)) = expG K 0 2 0 2 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul K.one (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [0, 3, 0, 3]. -/
theorem kun_03 : K.mul (bmS K [0, 0, 0, 0] [0, 3, 0, 3]) (K.mul (expT K 0 0) (expT K 3 3)) = expG K 0 3 0 3 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one (K.neg K.one)) = (K.mul K.one (K.mul K.one (K.neg K.one)))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [1, 0, 1, 0]. -/
theorem kun_10 : K.mul (bmS K [1, 0, 1, 0] [0, 0, 0, 0]) (K.mul (expT K 1 1) (expT K 0 0)) = expG K 1 0 1 0 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul K.one (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [1, 1, 1, 1]. -/
theorem kun_11 : K.mul (bmS K [1, 0, 1, 0] [0, 1, 0, 1]) (K.mul (expT K 1 1) (expT K 1 1)) = expG K 1 1 1 1 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul (K.neg K.one) (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [1, 2, 1, 2]. -/
theorem kun_12 : K.mul (bmS K [1, 0, 1, 0] [0, 2, 0, 2]) (K.mul (expT K 1 1) (expT K 2 2)) = expG K 1 2 1 2 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul (K.neg K.one) (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [1, 3, 1, 3]. -/
theorem kun_13 : K.mul (bmS K [1, 0, 1, 0] [0, 3, 0, 3]) (K.mul (expT K 1 1) (expT K 3 3)) = expG K 1 3 1 3 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg (K.neg K.one))) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one (K.neg K.one)) = (K.mul (K.neg (K.neg K.one)) (K.mul K.one (K.neg K.one)))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [2, 0, 2, 0]. -/
theorem kun_20 : K.mul (bmS K [2, 0, 2, 0] [0, 0, 0, 0]) (K.mul (expT K 2 2) (expT K 0 0)) = expG K 2 0 2 0 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul K.one (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [2, 1, 2, 1]. -/
theorem kun_21 : K.mul (bmS K [2, 0, 2, 0] [0, 1, 0, 1]) (K.mul (expT K 2 2) (expT K 1 1)) = expG K 2 1 2 1 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul (K.neg K.one) (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [2, 2, 2, 2]. -/
theorem kun_22 : K.mul (bmS K [2, 0, 2, 0] [0, 2, 0, 2]) (K.mul (expT K 2 2) (expT K 2 2)) = expG K 2 2 2 2 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one K.one) = (K.mul (K.neg K.one) (K.mul K.one K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [2, 3, 2, 3]. -/
theorem kun_23 : K.mul (bmS K [2, 0, 2, 0] [0, 3, 0, 3]) (K.mul (expT K 2 2) (expT K 3 3)) = expG K 2 3 2 3 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg (K.neg K.one))) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul K.one (K.neg K.one)) = (K.mul (K.neg (K.neg K.one)) (K.mul K.one (K.neg K.one)))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [3, 0, 3, 0]. -/
theorem kun_30 : K.mul (bmS K [3, 0, 3, 0] [0, 0, 0, 0]) (K.mul (expT K 3 3) (expT K 0 0)) = expG K 3 0 3 0 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul (K.neg K.one) K.one) = (K.mul K.one (K.mul (K.neg K.one) K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [3, 1, 3, 1]. -/
theorem kun_31 : K.mul (bmS K [3, 0, 3, 0] [0, 1, 0, 1]) (K.mul (expT K 3 3) (expT K 1 1)) = expG K 3 1 3 1 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg (K.neg K.one))) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul (K.neg K.one) K.one) = (K.mul (K.neg (K.neg K.one)) (K.mul (K.neg K.one) K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [3, 2, 3, 2]. -/
theorem kun_32 : K.mul (bmS K [3, 0, 3, 0] [0, 2, 0, 2]) (K.mul (expT K 3 3) (expT K 2 2)) = expG K 3 2 3 2 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg (K.neg K.one))) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul (K.neg K.one) K.one) = (K.mul (K.neg (K.neg K.one)) (K.mul (K.neg K.one) K.one))
  lib_ring

/-- Künneth: exp θ_1 · exp θ_2 at [3, 3, 3, 3]. -/
theorem kun_33 : K.mul (bmS K [3, 0, 3, 0] [0, 3, 0, 3]) (K.mul (expT K 3 3) (expT K 3 3)) = expG K 3 3 3 3 := by
  show K.mul (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one (K.neg (K.neg (K.neg (K.neg K.one))))) (K.mul (K.mul K.one K.one) (K.mul (K.mul K.one K.one) K.one)))) (K.mul (K.neg K.one) (K.neg K.one)) = (K.mul (K.neg (K.neg (K.neg (K.neg K.one)))) (K.mul (K.neg K.one) (K.neg K.one)))
  lib_ring

end

end SCBFourExp2

#print axioms SCBFourExp2.kun_00
#print axioms SCBFourExp2.kun_01
#print axioms SCBFourExp2.kun_02
#print axioms SCBFourExp2.kun_03
#print axioms SCBFourExp2.kun_10
#print axioms SCBFourExp2.kun_11
#print axioms SCBFourExp2.kun_12
#print axioms SCBFourExp2.kun_13
#print axioms SCBFourExp2.kun_20
#print axioms SCBFourExp2.kun_21
#print axioms SCBFourExp2.kun_22
#print axioms SCBFourExp2.kun_23
#print axioms SCBFourExp2.kun_30
#print axioms SCBFourExp2.kun_31
#print axioms SCBFourExp2.kun_32
#print axioms SCBFourExp2.kun_33

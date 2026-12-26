/-
  lang/SCBFourExp1 — SC_MAP step S11-B6, Fourier route, statement FourExp1 of work/open/SCBFourExp.lean (g = 1). On the
  exterior model Λ(x, y) ⊗ Λ(x', y') of A × Â (digit lists [a, c] of lang/SCBExtMul: 0 = 1, 1 = x, 2 = y, 3 = x ∧ y),
  θ = x x' + y y' = e_[1,1] + e_[2,2] and its square is θ^2 = −2 e_[3,3] (theta12, theta21, theta11, theta22,
  thetaL12, thetaL21), so exp θ = e_[0,0] + e_[1,1] + e_[2,2] − e_[3,3] (expT; exp_top: 2 · (top coefficient) = the
  coefficient of θ^2, no division). The correspondence action a ↦ p2_*(p1^* e_a · exp θ) (corr: Koszul product
  bmS [a, 0] [b, c] and push-forward = the coefficient of x ∧ y in the first factor, is3) is
      1 ↦ −x' ∧ y',   x ↦ y',   y ↦ −x',   x ∧ y ↦ 1                                       (four_ac, 16 entries)
  i.e. the digit map of lang/SCBExtFour.fd (0 ↔ 3) followed by the polarisation identification x' ↔ y, with signs.
    is3, expT, tm, corr, theta12, theta21, theta11, theta22, thetaL12, thetaL21, exp_top, four_00, four_01, four_02, four_03, four_10, four_11, four_12, four_13, four_20, four_21, four_22, four_23, four_30, four_31, four_32, four_33
  Lean 4 core plus lang/SCBExtMul; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMul

namespace SCBFourExp1

open DetChain LibRing SCBExtMul

section
variable {R : Type} (K : CRing R)

/-- the push-forward test: 1 on the top digit 3 (x ∧ y), 0 otherwise. -/
def is3 : Nat → R
  | 0 => K.zero
  | 1 => K.zero
  | 2 => K.zero
  | 3 => K.one
  | _ + 4 => K.zero

/-- the coefficients of exp θ = 1 + θ + θ^2 / 2 on the digit pairs [b, c]. -/
def expT : Nat → Nat → R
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
  | 3, 3 => K.neg K.one
  | 3, _ + 4 => K.zero
  | _ + 4, 0 => K.zero
  | _ + 4, 1 => K.zero
  | _ + 4, 2 => K.zero
  | _ + 4, 3 => K.zero
  | _ + 4, _ + 4 => K.zero

/-- one term of p2_*(p1^* e_a · Z) at [b, c]. -/
def tm (Z : Nat → Nat → R) (a b c : Nat) : R := K.mul (K.mul (is3 K (pr a b)) (bmS K [a, 0] [b, c])) (Z b c)

/-- the action of the correspondence Z on e_a, coefficient of e'_c. -/
def corr (Z : Nat → Nat → R) (a c : Nat) : R :=
  K.add (K.add (K.add (tm K Z a 0 c) (tm K Z a 1 c)) (tm K Z a 2 c)) (tm K Z a 3 c)

theorem theta12 : bmS K [1, 1] [2, 2] = K.neg K.one := by
  show K.mul (K.mul K.one (K.neg K.one)) (K.mul (K.mul K.one K.one) K.one) = K.neg K.one
  lib_ring

theorem theta21 : bmS K [2, 2] [1, 1] = K.neg K.one := by
  show K.mul (K.mul (K.neg K.one) (K.neg K.one)) (K.mul (K.mul (K.neg K.one) K.one) K.one) = K.neg K.one
  lib_ring

theorem theta11 : bmS K [1, 1] [1, 1] = K.zero := by
  show K.mul (K.mul K.zero (K.neg K.one)) (K.mul (K.mul K.zero K.one) K.one) = K.zero
  lib_ring

theorem theta22 : bmS K [2, 2] [2, 2] = K.zero := by
  show K.mul (K.mul K.zero (K.neg K.one)) (K.mul (K.mul K.zero K.one) K.one) = K.zero
  lib_ring

theorem thetaL12 : bmL [1, 1] [2, 2] = [3, 3] := rfl

theorem thetaL21 : bmL [2, 2] [1, 1] = [3, 3] := rfl

/-- **2 · (top coefficient of exp θ) = coefficient of θ^2 on e_[3,3].** -/
theorem exp_top : K.mul (K.add K.one K.one) (expT K 3 3) = K.add (bmS K [1, 1] [2, 2]) (bmS K [2, 2] [1, 1]) := by
  rw [theta12, theta21]
  show K.mul (K.add K.one K.one) (K.neg K.one) = K.add (K.neg K.one) (K.neg K.one)
  lib_ring

theorem four_00 : corr K (expT K) 0 0 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_01 : corr K (expT K) 0 1 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_02 : corr K (expT K) 0 2 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_03 : corr K (expT K) 0 3 = K.neg K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one)) = K.neg K.one
  lib_ring

theorem four_10 : corr K (expT K) 1 0 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_11 : corr K (expT K) 1 1 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_12 : corr K (expT K) 1 2 = K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.one
  lib_ring

theorem four_13 : corr K (expT K) 1 3 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one)) = K.zero
  lib_ring

theorem four_20 : corr K (expT K) 2 0 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_21 : corr K (expT K) 2 1 = K.neg K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.neg K.one
  lib_ring

theorem four_22 : corr K (expT K) 2 2 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_23 : corr K (expT K) 2 3 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.zero) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.neg K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.zero) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one)) = K.zero
  lib_ring

theorem four_30 : corr K (expT K) 3 0 = K.one := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.one
  lib_ring

theorem four_31 : corr K (expT K) 3 1 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_32 : corr K (expT K) 3 2 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.one))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) = K.zero
  lib_ring

theorem four_33 : corr K (expT K) 3 3 = K.zero := by
  show K.add (K.add (K.add (K.mul (K.mul (K.one) (K.mul (K.mul (K.one) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero)) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.zero))) (K.mul (K.mul (K.one) (K.mul (K.mul (K.zero) K.one) (K.mul (K.mul (K.one) K.one) K.one))) (K.neg K.one)) = K.zero
  lib_ring

end

end SCBFourExp1

#print axioms SCBFourExp1.is3
#print axioms SCBFourExp1.expT
#print axioms SCBFourExp1.tm
#print axioms SCBFourExp1.corr
#print axioms SCBFourExp1.theta12
#print axioms SCBFourExp1.theta21
#print axioms SCBFourExp1.theta11
#print axioms SCBFourExp1.theta22
#print axioms SCBFourExp1.thetaL12
#print axioms SCBFourExp1.thetaL21
#print axioms SCBFourExp1.exp_top
#print axioms SCBFourExp1.four_00
#print axioms SCBFourExp1.four_01
#print axioms SCBFourExp1.four_02
#print axioms SCBFourExp1.four_03
#print axioms SCBFourExp1.four_10
#print axioms SCBFourExp1.four_11
#print axioms SCBFourExp1.four_12
#print axioms SCBFourExp1.four_13
#print axioms SCBFourExp1.four_20
#print axioms SCBFourExp1.four_21
#print axioms SCBFourExp1.four_22
#print axioms SCBFourExp1.four_23
#print axioms SCBFourExp1.four_30
#print axioms SCBFourExp1.four_31
#print axioms SCBFourExp1.four_32
#print axioms SCBFourExp1.four_33

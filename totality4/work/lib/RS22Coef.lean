/-
  lib/RS22Coef.lean — T46 shared library, cycle 635 (G424): all coefficients of the 2×2 ⊗ 2×2 Rankin–Selberg local factor.

  Any commutative ring, A, B 2×2 (t₁, d₁, t₂, d₂), X = fl 2 (A⊗B) (4×4):
    rs_c1   c₁ = t₁t₂
    rs_c2   c₂ = t₁²d₂ + t₂²d₁ − 2d₁d₂
    rs_c3   c₃ = d₁d₂t₁t₂
    rs_c4   c₄ = d₁²d₂²
  (Hence L(A×B, x) = 1 − t₁t₂x + (t₁²d₂ + t₂²d₁ − 2d₁d₂)x² − d₁d₂t₁t₂x³ + d₁²d₂²x⁴, CharPolyC.char_std.)
  Lean 4 core only, no axioms.
-/
import lib.CoefMult

namespace LibRS22Coef
open DetChain LibRing LibSum LibSemi LibMat LibKron LibKronDetGen LibCharPolyC

variable {R : Type} (K : CRing R) (A B : Nat → Nat → R)

theorem e00 : fl 2 (kron K A B) 0 0 = K.mul (A 0 0) (B 0 0) := rfl
theorem e01 : fl 2 (kron K A B) 0 1 = K.mul (A 0 0) (B 0 1) := rfl
theorem e02 : fl 2 (kron K A B) 0 2 = K.mul (A 0 1) (B 0 0) := rfl
theorem e03 : fl 2 (kron K A B) 0 3 = K.mul (A 0 1) (B 0 1) := rfl
theorem e10 : fl 2 (kron K A B) 1 0 = K.mul (A 0 0) (B 1 0) := rfl
theorem e11 : fl 2 (kron K A B) 1 1 = K.mul (A 0 0) (B 1 1) := rfl
theorem e12 : fl 2 (kron K A B) 1 2 = K.mul (A 0 1) (B 1 0) := rfl
theorem e13 : fl 2 (kron K A B) 1 3 = K.mul (A 0 1) (B 1 1) := rfl
theorem e20 : fl 2 (kron K A B) 2 0 = K.mul (A 1 0) (B 0 0) := rfl
theorem e21 : fl 2 (kron K A B) 2 1 = K.mul (A 1 0) (B 0 1) := rfl
theorem e22 : fl 2 (kron K A B) 2 2 = K.mul (A 1 1) (B 0 0) := rfl
theorem e23 : fl 2 (kron K A B) 2 3 = K.mul (A 1 1) (B 0 1) := rfl
theorem e30 : fl 2 (kron K A B) 3 0 = K.mul (A 1 0) (B 1 0) := rfl
theorem e31 : fl 2 (kron K A B) 3 1 = K.mul (A 1 0) (B 1 1) := rfl
theorem e32 : fl 2 (kron K A B) 3 2 = K.mul (A 1 1) (B 1 0) := rfl
theorem e33 : fl 2 (kron K A B) 3 3 = K.mul (A 1 1) (B 1 1) := rfl

theorem rs_c1 : c K 1 4 (fl 2 (kron K A B)) = K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1)) := by
  rw [c1]
  show K.add (fl 2 (kron K A B) 0 0) (K.add (fl 2 (kron K A B) 1 1) (K.add (fl 2 (kron K A B) 2 2) (K.add (fl 2 (kron K A B) 3 3) K.zero))) = _
  try rw [e00 K A B]
  try rw [e01 K A B]
  try rw [e02 K A B]
  try rw [e03 K A B]
  try rw [e10 K A B]
  try rw [e11 K A B]
  try rw [e12 K A B]
  try rw [e13 K A B]
  try rw [e20 K A B]
  try rw [e21 K A B]
  try rw [e22 K A B]
  try rw [e23 K A B]
  try rw [e30 K A B]
  try rw [e31 K A B]
  try rw [e32 K A B]
  try rw [e33 K A B]
  lib_ring

theorem rs_c2 : c K 2 4 (fl 2 (kron K A B)) = K.add (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.mul (K.mul (K.add (B 0 0) (B 1 1)) (K.add (B 0 0) (B 1 1))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))))) := by
  rw [c2, LibE2Small.e2_four]
  try rw [e00 K A B]
  try rw [e01 K A B]
  try rw [e02 K A B]
  try rw [e03 K A B]
  try rw [e10 K A B]
  try rw [e11 K A B]
  try rw [e12 K A B]
  try rw [e13 K A B]
  try rw [e20 K A B]
  try rw [e21 K A B]
  try rw [e22 K A B]
  try rw [e23 K A B]
  try rw [e30 K A B]
  try rw [e31 K A B]
  try rw [e32 K A B]
  try rw [e33 K A B]
  lib_ring

theorem rs_c3 : c K 3 4 (fl 2 (kron K A B)) = K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) (K.mul (K.add (A 0 0) (A 1 1)) (K.add (B 0 0) (B 1 1))) := by
  rw [LibE3Rec.c3_e3, LibE3Small.e3_four]
  try rw [e00 K A B]
  try rw [e01 K A B]
  try rw [e02 K A B]
  try rw [e03 K A B]
  try rw [e10 K A B]
  try rw [e11 K A B]
  try rw [e12 K A B]
  try rw [e13 K A B]
  try rw [e20 K A B]
  try rw [e21 K A B]
  try rw [e22 K A B]
  try rw [e23 K A B]
  try rw [e30 K A B]
  try rw [e31 K A B]
  try rw [e32 K A B]
  try rw [e33 K A B]
  lib_ring

theorem rs_c4 : c K 4 4 (fl 2 (kron K A B)) = K.mul (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0))))) := by
  rw [cn, LibDet4.det_four]
  unfold LibDet4.det4f
  try rw [e00 K A B]
  try rw [e01 K A B]
  try rw [e02 K A B]
  try rw [e03 K A B]
  try rw [e10 K A B]
  try rw [e11 K A B]
  try rw [e12 K A B]
  try rw [e13 K A B]
  try rw [e20 K A B]
  try rw [e21 K A B]
  try rw [e22 K A B]
  try rw [e23 K A B]
  try rw [e30 K A B]
  try rw [e31 K A B]
  try rw [e32 K A B]
  try rw [e33 K A B]
  lib_ring

end LibRS22Coef

#print axioms LibRS22Coef.rs_c2
#print axioms LibRS22Coef.rs_c3
#print axioms LibRS22Coef.rs_c4

#print axioms LibRS22Coef.e00
#print axioms LibRS22Coef.e01
#print axioms LibRS22Coef.e02
#print axioms LibRS22Coef.e03
#print axioms LibRS22Coef.e10
#print axioms LibRS22Coef.e11
#print axioms LibRS22Coef.e12
#print axioms LibRS22Coef.e13
#print axioms LibRS22Coef.e20
#print axioms LibRS22Coef.e21
#print axioms LibRS22Coef.e22
#print axioms LibRS22Coef.e23
#print axioms LibRS22Coef.e30
#print axioms LibRS22Coef.e31
#print axioms LibRS22Coef.e32
#print axioms LibRS22Coef.e33
#print axioms LibRS22Coef.rs_c1

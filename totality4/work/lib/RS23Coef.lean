/-
  lib/RS23Coef.lean — T46 shared library, cycle 643 (G434): c₁, c₂ of the 2×2 ⊗ 3×3 Rankin–Selberg local factor.

  Any commutative ring, A 2×2 (t, d), B 3×3 (b₁ = c₁B, b₂ = c₂B), X = fl 3 (A⊗B) (6×6):
    rs23_c1   c₁ = t·b₁
    rs23_c2   c₂ = t²b₂ + d·b₁² − 2d·b₂            (exact form of E2Kron's doubled form)
  Lean 4 core only, no axioms.
-/
import lib.FixCong

namespace LibRS23Coef
open DetChain LibRing LibSum LibSemi LibMat LibKron LibKronDetGen LibCharPolyC

variable {R : Type} (K : CRing R) (A B : Nat → Nat → R)

theorem e00 : fl 3 (kron K A B) 0 0 = K.mul (A 0 0) (B 0 0) := rfl
theorem e01 : fl 3 (kron K A B) 0 1 = K.mul (A 0 0) (B 0 1) := rfl
theorem e02 : fl 3 (kron K A B) 0 2 = K.mul (A 0 0) (B 0 2) := rfl
theorem e03 : fl 3 (kron K A B) 0 3 = K.mul (A 0 1) (B 0 0) := rfl
theorem e04 : fl 3 (kron K A B) 0 4 = K.mul (A 0 1) (B 0 1) := rfl
theorem e05 : fl 3 (kron K A B) 0 5 = K.mul (A 0 1) (B 0 2) := rfl
theorem e10 : fl 3 (kron K A B) 1 0 = K.mul (A 0 0) (B 1 0) := rfl
theorem e11 : fl 3 (kron K A B) 1 1 = K.mul (A 0 0) (B 1 1) := rfl
theorem e12 : fl 3 (kron K A B) 1 2 = K.mul (A 0 0) (B 1 2) := rfl
theorem e13 : fl 3 (kron K A B) 1 3 = K.mul (A 0 1) (B 1 0) := rfl
theorem e14 : fl 3 (kron K A B) 1 4 = K.mul (A 0 1) (B 1 1) := rfl
theorem e15 : fl 3 (kron K A B) 1 5 = K.mul (A 0 1) (B 1 2) := rfl
theorem e20 : fl 3 (kron K A B) 2 0 = K.mul (A 0 0) (B 2 0) := rfl
theorem e21 : fl 3 (kron K A B) 2 1 = K.mul (A 0 0) (B 2 1) := rfl
theorem e22 : fl 3 (kron K A B) 2 2 = K.mul (A 0 0) (B 2 2) := rfl
theorem e23 : fl 3 (kron K A B) 2 3 = K.mul (A 0 1) (B 2 0) := rfl
theorem e24 : fl 3 (kron K A B) 2 4 = K.mul (A 0 1) (B 2 1) := rfl
theorem e25 : fl 3 (kron K A B) 2 5 = K.mul (A 0 1) (B 2 2) := rfl
theorem e30 : fl 3 (kron K A B) 3 0 = K.mul (A 1 0) (B 0 0) := rfl
theorem e31 : fl 3 (kron K A B) 3 1 = K.mul (A 1 0) (B 0 1) := rfl
theorem e32 : fl 3 (kron K A B) 3 2 = K.mul (A 1 0) (B 0 2) := rfl
theorem e33 : fl 3 (kron K A B) 3 3 = K.mul (A 1 1) (B 0 0) := rfl
theorem e34 : fl 3 (kron K A B) 3 4 = K.mul (A 1 1) (B 0 1) := rfl
theorem e35 : fl 3 (kron K A B) 3 5 = K.mul (A 1 1) (B 0 2) := rfl
theorem e40 : fl 3 (kron K A B) 4 0 = K.mul (A 1 0) (B 1 0) := rfl
theorem e41 : fl 3 (kron K A B) 4 1 = K.mul (A 1 0) (B 1 1) := rfl
theorem e42 : fl 3 (kron K A B) 4 2 = K.mul (A 1 0) (B 1 2) := rfl
theorem e43 : fl 3 (kron K A B) 4 3 = K.mul (A 1 1) (B 1 0) := rfl
theorem e44 : fl 3 (kron K A B) 4 4 = K.mul (A 1 1) (B 1 1) := rfl
theorem e45 : fl 3 (kron K A B) 4 5 = K.mul (A 1 1) (B 1 2) := rfl
theorem e50 : fl 3 (kron K A B) 5 0 = K.mul (A 1 0) (B 2 0) := rfl
theorem e51 : fl 3 (kron K A B) 5 1 = K.mul (A 1 0) (B 2 1) := rfl
theorem e52 : fl 3 (kron K A B) 5 2 = K.mul (A 1 0) (B 2 2) := rfl
theorem e53 : fl 3 (kron K A B) 5 3 = K.mul (A 1 1) (B 2 0) := rfl
theorem e54 : fl 3 (kron K A B) 5 4 = K.mul (A 1 1) (B 2 1) := rfl
theorem e55 : fl 3 (kron K A B) 5 5 = K.mul (A 1 1) (B 2 2) := rfl

theorem rs23_c1 : c K 1 6 (fl 3 (kron K A B)) = K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.add (B 0 0) (B 1 1)) (B 2 2)) := by
  rw [c1]
  show K.add (fl 3 (kron K A B) 0 0) (K.add (fl 3 (kron K A B) 1 1) (K.add (fl 3 (kron K A B) 2 2) (K.add (fl 3 (kron K A B) 3 3) (K.add (fl 3 (kron K A B) 4 4) (K.add (fl 3 (kron K A B) 5 5) K.zero))))) = _
  (try rw [e00 K A B])
  (try rw [e01 K A B])
  (try rw [e02 K A B])
  (try rw [e03 K A B])
  (try rw [e04 K A B])
  (try rw [e05 K A B])
  (try rw [e10 K A B])
  (try rw [e11 K A B])
  (try rw [e12 K A B])
  (try rw [e13 K A B])
  (try rw [e14 K A B])
  (try rw [e15 K A B])
  (try rw [e20 K A B])
  (try rw [e21 K A B])
  (try rw [e22 K A B])
  (try rw [e23 K A B])
  (try rw [e24 K A B])
  (try rw [e25 K A B])
  (try rw [e30 K A B])
  (try rw [e31 K A B])
  (try rw [e32 K A B])
  (try rw [e33 K A B])
  (try rw [e34 K A B])
  (try rw [e35 K A B])
  (try rw [e40 K A B])
  (try rw [e41 K A B])
  (try rw [e42 K A B])
  (try rw [e43 K A B])
  (try rw [e44 K A B])
  (try rw [e45 K A B])
  (try rw [e50 K A B])
  (try rw [e51 K A B])
  (try rw [e52 K A B])
  (try rw [e53 K A B])
  (try rw [e54 K A B])
  (try rw [e55 K A B])
  lib_ring

theorem rs23_c2 : c K 2 6 (fl 3 (kron K A B))
    = K.add (K.add (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (K.add (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (B 0 0) (B 2 2)) (K.neg (K.mul (B 0 2) (B 2 0))))) (K.add (K.mul (B 1 1) (B 2 2)) (K.neg (K.mul (B 1 2) (B 2 1)))))) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.mul (K.add (K.add (B 0 0) (B 1 1)) (B 2 2)) (K.add (K.add (B 0 0) (B 1 1)) (B 2 2))))) (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0)))) (K.add (K.add (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (B 0 0) (B 2 2)) (K.neg (K.mul (B 0 2) (B 2 0))))) (K.add (K.mul (B 1 1) (B 2 2)) (K.neg (K.mul (B 1 2) (B 2 1)))))))) := by
  rw [c2, LibE2Sym2Three.e2_six]
  (try rw [e00 K A B])
  (try rw [e01 K A B])
  (try rw [e02 K A B])
  (try rw [e03 K A B])
  (try rw [e04 K A B])
  (try rw [e05 K A B])
  (try rw [e10 K A B])
  (try rw [e11 K A B])
  (try rw [e12 K A B])
  (try rw [e13 K A B])
  (try rw [e14 K A B])
  (try rw [e15 K A B])
  (try rw [e20 K A B])
  (try rw [e21 K A B])
  (try rw [e22 K A B])
  (try rw [e23 K A B])
  (try rw [e24 K A B])
  (try rw [e25 K A B])
  (try rw [e30 K A B])
  (try rw [e31 K A B])
  (try rw [e32 K A B])
  (try rw [e33 K A B])
  (try rw [e34 K A B])
  (try rw [e35 K A B])
  (try rw [e40 K A B])
  (try rw [e41 K A B])
  (try rw [e42 K A B])
  (try rw [e43 K A B])
  (try rw [e44 K A B])
  (try rw [e45 K A B])
  (try rw [e50 K A B])
  (try rw [e51 K A B])
  (try rw [e52 K A B])
  (try rw [e53 K A B])
  (try rw [e54 K A B])
  (try rw [e55 K A B])
  lib_ring

end LibRS23Coef

#print axioms LibRS23Coef.rs23_c1
#print axioms LibRS23Coef.rs23_c2

#print axioms LibRS23Coef.e00
#print axioms LibRS23Coef.e01
#print axioms LibRS23Coef.e02
#print axioms LibRS23Coef.e03
#print axioms LibRS23Coef.e04
#print axioms LibRS23Coef.e05
#print axioms LibRS23Coef.e10
#print axioms LibRS23Coef.e11
#print axioms LibRS23Coef.e12
#print axioms LibRS23Coef.e13
#print axioms LibRS23Coef.e14
#print axioms LibRS23Coef.e15
#print axioms LibRS23Coef.e20
#print axioms LibRS23Coef.e21
#print axioms LibRS23Coef.e22
#print axioms LibRS23Coef.e23
#print axioms LibRS23Coef.e24
#print axioms LibRS23Coef.e25
#print axioms LibRS23Coef.e30
#print axioms LibRS23Coef.e31
#print axioms LibRS23Coef.e32
#print axioms LibRS23Coef.e33
#print axioms LibRS23Coef.e34
#print axioms LibRS23Coef.e35
#print axioms LibRS23Coef.e40
#print axioms LibRS23Coef.e41
#print axioms LibRS23Coef.e42
#print axioms LibRS23Coef.e43
#print axioms LibRS23Coef.e44
#print axioms LibRS23Coef.e45
#print axioms LibRS23Coef.e50
#print axioms LibRS23Coef.e51
#print axioms LibRS23Coef.e52
#print axioms LibRS23Coef.e53
#print axioms LibRS23Coef.e54
#print axioms LibRS23Coef.e55

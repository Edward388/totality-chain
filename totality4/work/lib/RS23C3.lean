/-
  lib/RS23C3.lean — T46 shared library, cycle 653 (G456): c₃ of the 2⊗3 Rankin–Selberg local factor.

  A 2×2 (t, d), B 3×3 (b₁, b₂, b₃):  c₃(A⊗B) = t³b₃ + t d b₁b₂ − 3t d b₃
  Lean 4 core only, no axioms.
-/
import lib.CoefMult5

namespace LibRS23C3
open DetChain LibRing LibSum LibSemi LibMat LibKron LibKronDetGen LibCharPolyC

variable {R : Type} (K : CRing R) (A B : Nat → Nat → R)

set_option maxRecDepth 200000 in
theorem rs23_c3 : c K 3 6 (fl 3 (kron K A B)) = (K.add (K.add (K.mul (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (A 0 0) (A 1 1))) (K.add (A 0 0) (A 1 1))) (K.add (K.add (K.add (K.mul (K.mul (B 0 0) (B 1 1)) (B 2 2)) (K.mul (K.mul (B 0 1) (B 1 2)) (B 2 0))) (K.mul (K.mul (B 0 2) (B 1 0)) (B 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (B 0 2) (B 1 1)) (B 2 0)) (K.mul (K.mul (B 0 0) (B 1 2)) (B 2 1))) (K.mul (K.mul (B 0 1) (B 1 0)) (B 2 2)))))) (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.mul (K.add (K.add (B 0 0) (B 1 1)) (B 2 2)) (K.add (K.add (K.add (K.mul (B 0 0) (B 1 1)) (K.neg (K.mul (B 0 1) (B 1 0)))) (K.add (K.mul (B 0 0) (B 2 2)) (K.neg (K.mul (B 0 2) (B 2 0))))) (K.add (K.mul (B 1 1) (B 2 2)) (K.neg (K.mul (B 1 2) (B 2 1)))))))) (K.neg (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul (K.add (A 0 0) (A 1 1)) (K.add (K.mul (A 0 0) (A 1 1)) (K.neg (K.mul (A 0 1) (A 1 0))))) (K.add (K.add (K.add (K.mul (K.mul (B 0 0) (B 1 1)) (B 2 2)) (K.mul (K.mul (B 0 1) (B 1 2)) (B 2 0))) (K.mul (K.mul (B 0 2) (B 1 0)) (B 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (B 0 2) (B 1 1)) (B 2 0)) (K.mul (K.mul (B 0 0) (B 1 2)) (B 2 1))) (K.mul (K.mul (B 0 1) (B 1 0)) (B 2 2))))))))) := by
  rw [LibE3Rec.c3_e3, LibE3Sym2Three.e3_six]
  (try rw [LibRS23Coef.e00 K A B])
  (try rw [LibRS23Coef.e01 K A B])
  (try rw [LibRS23Coef.e02 K A B])
  (try rw [LibRS23Coef.e03 K A B])
  (try rw [LibRS23Coef.e04 K A B])
  (try rw [LibRS23Coef.e05 K A B])
  (try rw [LibRS23Coef.e10 K A B])
  (try rw [LibRS23Coef.e11 K A B])
  (try rw [LibRS23Coef.e12 K A B])
  (try rw [LibRS23Coef.e13 K A B])
  (try rw [LibRS23Coef.e14 K A B])
  (try rw [LibRS23Coef.e15 K A B])
  (try rw [LibRS23Coef.e20 K A B])
  (try rw [LibRS23Coef.e21 K A B])
  (try rw [LibRS23Coef.e22 K A B])
  (try rw [LibRS23Coef.e23 K A B])
  (try rw [LibRS23Coef.e24 K A B])
  (try rw [LibRS23Coef.e25 K A B])
  (try rw [LibRS23Coef.e30 K A B])
  (try rw [LibRS23Coef.e31 K A B])
  (try rw [LibRS23Coef.e32 K A B])
  (try rw [LibRS23Coef.e33 K A B])
  (try rw [LibRS23Coef.e34 K A B])
  (try rw [LibRS23Coef.e35 K A B])
  (try rw [LibRS23Coef.e40 K A B])
  (try rw [LibRS23Coef.e41 K A B])
  (try rw [LibRS23Coef.e42 K A B])
  (try rw [LibRS23Coef.e43 K A B])
  (try rw [LibRS23Coef.e44 K A B])
  (try rw [LibRS23Coef.e45 K A B])
  (try rw [LibRS23Coef.e50 K A B])
  (try rw [LibRS23Coef.e51 K A B])
  (try rw [LibRS23Coef.e52 K A B])
  (try rw [LibRS23Coef.e53 K A B])
  (try rw [LibRS23Coef.e54 K A B])
  (try rw [LibRS23Coef.e55 K A B])
  lib_ring

end LibRS23C3

#print axioms LibRS23C3.rs23_c3

/-
  lib/Ext3Pow.lean — T46 shared library, cycle 601 (G324, G325): ∧³ (4×4) and powers, x coefficient of the local factor.

  any commutative ring, M any 4×4:
    ext3_pow    ∧³(M^k) = (∧³M)^k
    ext3_lin    ∃ Q, det(I − x∧³M) = 1 − c₃x + x²Q
  Lean 4 core only, no axioms.
-/
import lib.AdjExt3

namespace LibExt3Pow
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem eid_0_0 : LibExt3Four.ext3 K (ident (toSemi K)) 0 0 = idM K 0 0 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.one; lib_ring
theorem eid_0_1 : LibExt3Four.ext3 K (ident (toSemi K)) 0 1 = idM K 0 1 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)))) = K.zero; lib_ring
theorem eid_0_2 : LibExt3Four.ext3 K (ident (toSemi K)) 0 2 = idM K 0 2 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.one K.zero) K.one)) (K.mul (K.mul K.zero K.zero) K.zero)))) = K.zero; lib_ring
theorem eid_0_3 : LibExt3Four.ext3 K (ident (toSemi K)) 0 3 = idM K 0 3 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.one) K.one)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.zero K.zero) K.one)) (K.mul (K.mul K.zero K.one) K.zero)))) = K.zero; lib_ring
theorem eid_1_0 : LibExt3Four.ext3 K (ident (toSemi K)) 1 0 = idM K 1 0 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)))) = K.zero; lib_ring
theorem eid_1_1 : LibExt3Four.ext3 K (ident (toSemi K)) 1 1 = idM K 1 1 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.one; lib_ring
theorem eid_1_2 : LibExt3Four.ext3 K (ident (toSemi K)) 1 2 = idM K 1 2 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.zero; lib_ring
theorem eid_1_3 : LibExt3Four.ext3 K (ident (toSemi K)) 1 3 = idM K 1 3 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.one) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.one) K.one)))) = K.zero; lib_ring
theorem eid_2_0 : LibExt3Four.ext3 K (ident (toSemi K)) 2 0 = idM K 2 0 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) K.zero) (K.mul (K.mul K.zero K.one) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.one K.one) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)))) = K.zero; lib_ring
theorem eid_2_1 : LibExt3Four.ext3 K (ident (toSemi K)) 2 1 = idM K 2 1 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.zero) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.zero; lib_ring
theorem eid_2_2 : LibExt3Four.ext3 K (ident (toSemi K)) 2 2 = idM K 2 2 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.one; lib_ring
theorem eid_2_3 : LibExt3Four.ext3 K (ident (toSemi K)) 2 3 = idM K 2 3 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.zero; lib_ring
theorem eid_3_0 : LibExt3Four.ext3 K (ident (toSemi K)) 3 0 = idM K 3 0 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.one K.one) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.zero K.one) K.zero)) (K.mul (K.mul K.one K.zero) K.zero)))) = K.zero; lib_ring
theorem eid_3_1 : LibExt3Four.ext3 K (ident (toSemi K)) 3 1 = idM K 3 1 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) K.one) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.one K.zero) K.one)))) = K.zero; lib_ring
theorem eid_3_2 : LibExt3Four.ext3 K (ident (toSemi K)) 3 2 = idM K 3 2 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.zero K.one) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.zero; lib_ring
theorem eid_3_3 : LibExt3Four.ext3 K (ident (toSemi K)) 3 3 = idM K 3 3 := by
  show (K.add (K.add (K.add (K.mul (K.mul K.one K.one) K.one) (K.mul (K.mul K.zero K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.zero)) (K.neg (K.add (K.add (K.mul (K.mul K.zero K.one) K.zero) (K.mul (K.mul K.one K.zero) K.zero)) (K.mul (K.mul K.zero K.zero) K.one)))) = K.one; lib_ring

theorem ext3_id (i j : Nat) (hi : i < 4) (hj : j < 4) : LibExt3Four.ext3 K (ident (toSemi K)) i j = idM K i j := by
  rcases LibSym3Tri.four i hi with rfl | rfl | rfl | rfl <;> rcases LibSym3Tri.four j hj with rfl | rfl | rfl | rfl
  · exact eid_0_0 K
  · exact eid_0_1 K
  · exact eid_0_2 K
  · exact eid_0_3 K
  · exact eid_1_0 K
  · exact eid_1_1 K
  · exact eid_1_2 K
  · exact eid_1_3 K
  · exact eid_2_0 K
  · exact eid_2_1 K
  · exact eid_2_2 K
  · exact eid_2_3 K
  · exact eid_3_0 K
  · exact eid_3_1 K
  · exact eid_3_2 K
  · exact eid_3_3 K

theorem ext3_pow : ∀ k i j, i < 4 → j < 4 →
    LibExt3Four.ext3 K (mpow (toSemi K) 4 M k) i j = mpow (toSemi K) 4 (LibExt3Four.ext3 K M) k i j
  | 0, i, j, hi, hj => ext3_id K i j hi hj
  | k + 1, i, j, hi, hj => by
    show LibExt3Four.ext3 K (mmul (toSemi K) 4 (mpow (toSemi K) 4 M k) M) i j = mmul (toSemi K) 4 (mpow (toSemi K) 4 (LibExt3Four.ext3 K M) k) (LibExt3Four.ext3 K M) i j
    refine (LibExt3Four.ext3_mul K (mpow (toSemi K) 4 M k) M i j hi hj).trans ?_
    exact LibAdj.mmul_congr_l K 4 _ _ _ i j (fun l hl => ext3_pow k i l hi hl)

theorem ext3_lin (x : R) : ∃ Q, det K 4 (imx K (LibExt3Four.ext3 K M) x) = K.add (K.add K.one (K.neg (K.mul x (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 3)))))) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 3))))))))) (K.mul (K.mul x x) Q) :=
  LibFunctorLin.gen_lin K x 4 (LibExt3Four.ext3 K M) _ (LibExt3Four.tr_ext3 K M)

end LibExt3Pow

#print axioms LibExt3Pow.ext3_pow
#print axioms LibExt3Pow.ext3_lin

#print axioms LibExt3Pow.eid_0_0
#print axioms LibExt3Pow.eid_0_1
#print axioms LibExt3Pow.eid_0_2
#print axioms LibExt3Pow.eid_0_3
#print axioms LibExt3Pow.eid_1_0
#print axioms LibExt3Pow.eid_1_1
#print axioms LibExt3Pow.eid_1_2
#print axioms LibExt3Pow.eid_1_3
#print axioms LibExt3Pow.eid_2_0
#print axioms LibExt3Pow.eid_2_1
#print axioms LibExt3Pow.eid_2_2
#print axioms LibExt3Pow.eid_2_3
#print axioms LibExt3Pow.eid_3_0
#print axioms LibExt3Pow.eid_3_1
#print axioms LibExt3Pow.eid_3_2
#print axioms LibExt3Pow.eid_3_3
#print axioms LibExt3Pow.ext3_id

/-
  lib/Ext2Three.lean — T46 shared library, cycle 586 (G306): exterior square ∧² of 3×3 matrices.

  Any commutative ring, M, N any 3×3, basis pairs (0,1), (0,2), (1,2):
    ext2 M          ∧²M (3×3, entries = 2×2 minors)
    tr_ext2         tr ∧²M = c₂(M)  (sum of principal 2×2 minors)
    ext2_mul        ∧²(MN) = ∧²M · ∧²N   (Cauchy–Binet, entrywise)
  (3×3 step of the matrix version of agent1 ExtSquareLocal; 4×4 is G304·G305.)
  Lean 4 core only, no axioms.
-/
import lib.BaseChangeTw

namespace LibExt2Three
open DetChain LibRing LibSum LibSemi LibMat

variable {R : Type} (K : CRing R)

def ext2 (M : Nat → Nat → R) : Nat → Nat → R := fun i j =>
  (cond (Nat.beq i 0) (cond (Nat.beq j 0) (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (cond (Nat.beq j 1) (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))))) (cond (Nat.beq i 1) (cond (Nat.beq j 0) (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))) (cond (Nat.beq j 1) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))))) (cond (Nat.beq j 0) (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) (cond (Nat.beq j 1) (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))))))

theorem tr_ext2 (M : Nat → Nat → R) : trace (toSemi K) 3 (ext2 K M) = (K.add (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0))))) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1))))) := by
  show (K.add (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) (K.add (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) K.zero))) = _
  lib_ring

variable (M N : Nat → Nat → R)

theorem mul_0_0 : ext2 K (mmul (toSemi K) 3 M N) 0 0 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 0 0 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (N 0 0) (N 1 1)) (K.neg (K.mul (N 0 1) (N 1 0))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (N 0 0) (N 2 1)) (K.neg (K.mul (N 0 1) (N 2 0))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) (K.add (K.mul (N 1 0) (N 2 1)) (K.neg (K.mul (N 1 1) (N 2 0))))) K.zero)))
  lib_ring
theorem mul_0_1 : ext2 K (mmul (toSemi K) 3 M N) 0 1 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 0 1 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (N 0 0) (N 1 2)) (K.neg (K.mul (N 0 2) (N 1 0))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (N 0 0) (N 2 2)) (K.neg (K.mul (N 0 2) (N 2 0))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) (K.add (K.mul (N 1 0) (N 2 2)) (K.neg (K.mul (N 1 2) (N 2 0))))) K.zero)))
  lib_ring
theorem mul_0_2 : ext2 K (mmul (toSemi K) 3 M N) 0 2 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 0 2 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))) (K.add (K.mul (N 0 1) (N 1 2)) (K.neg (K.mul (N 0 2) (N 1 1))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))) (K.add (K.mul (N 0 1) (N 2 2)) (K.neg (K.mul (N 0 2) (N 2 1))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))) (K.add (K.mul (N 1 1) (N 2 2)) (K.neg (K.mul (N 1 2) (N 2 1))))) K.zero)))
  lib_ring
theorem mul_1_0 : ext2 K (mmul (toSemi K) 3 M N) 1 0 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 1 0 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))) (K.add (K.mul (N 0 0) (N 1 1)) (K.neg (K.mul (N 0 1) (N 1 0))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) (K.add (K.mul (N 0 0) (N 2 1)) (K.neg (K.mul (N 0 1) (N 2 0))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))) (K.add (K.mul (N 1 0) (N 2 1)) (K.neg (K.mul (N 1 1) (N 2 0))))) K.zero)))
  lib_ring
theorem mul_1_1 : ext2 K (mmul (toSemi K) 3 M N) 1 1 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 1 1 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 0)) (K.add (K.mul (M 0 1) (N 1 0)) (K.add (K.mul (M 0 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))) (K.add (K.mul (N 0 0) (N 1 2)) (K.neg (K.mul (N 0 2) (N 1 0))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) (K.add (K.mul (N 0 0) (N 2 2)) (K.neg (K.mul (N 0 2) (N 2 0))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))) (K.add (K.mul (N 1 0) (N 2 2)) (K.neg (K.mul (N 1 2) (N 2 0))))) K.zero)))
  lib_ring
theorem mul_1_2 : ext2 K (mmul (toSemi K) 3 M N) 1 2 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 1 2 := by
  show (K.add (K.mul (K.add (K.mul (M 0 0) (N 0 1)) (K.add (K.mul (M 0 1) (N 1 1)) (K.add (K.mul (M 0 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 0 0) (N 0 2)) (K.add (K.mul (M 0 1) (N 1 2)) (K.add (K.mul (M 0 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))) (K.add (K.mul (N 0 1) (N 1 2)) (K.neg (K.mul (N 0 2) (N 1 1))))) (K.add (K.mul (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))) (K.add (K.mul (N 0 1) (N 2 2)) (K.neg (K.mul (N 0 2) (N 2 1))))) (K.add (K.mul (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))) (K.add (K.mul (N 1 1) (N 2 2)) (K.neg (K.mul (N 1 2) (N 2 1))))) K.zero)))
  lib_ring
theorem mul_2_0 : ext2 K (mmul (toSemi K) 3 M N) 2 0 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 2 0 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) (K.add (K.mul (N 0 0) (N 1 1)) (K.neg (K.mul (N 0 1) (N 1 0))))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))) (K.add (K.mul (N 0 0) (N 2 1)) (K.neg (K.mul (N 0 1) (N 2 0))))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) (K.add (K.mul (N 1 0) (N 2 1)) (K.neg (K.mul (N 1 1) (N 2 0))))) K.zero)))
  lib_ring
theorem mul_2_1 : ext2 K (mmul (toSemi K) 3 M N) 2 1 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 2 1 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 0)) (K.add (K.mul (M 1 1) (N 1 0)) (K.add (K.mul (M 1 2) (N 2 0)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 0)) (K.add (K.mul (M 2 1) (N 1 0)) (K.add (K.mul (M 2 2) (N 2 0)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) (K.add (K.mul (N 0 0) (N 1 2)) (K.neg (K.mul (N 0 2) (N 1 0))))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))) (K.add (K.mul (N 0 0) (N 2 2)) (K.neg (K.mul (N 0 2) (N 2 0))))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) (K.add (K.mul (N 1 0) (N 2 2)) (K.neg (K.mul (N 1 2) (N 2 0))))) K.zero)))
  lib_ring
theorem mul_2_2 : ext2 K (mmul (toSemi K) 3 M N) 2 2 = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) 2 2 := by
  show (K.add (K.mul (K.add (K.mul (M 1 0) (N 0 1)) (K.add (K.mul (M 1 1) (N 1 1)) (K.add (K.mul (M 1 2) (N 2 1)) K.zero))) (K.add (K.mul (M 2 0) (N 0 2)) (K.add (K.mul (M 2 1) (N 1 2)) (K.add (K.mul (M 2 2) (N 2 2)) K.zero)))) (K.neg (K.mul (K.add (K.mul (M 1 0) (N 0 2)) (K.add (K.mul (M 1 1) (N 1 2)) (K.add (K.mul (M 1 2) (N 2 2)) K.zero))) (K.add (K.mul (M 2 0) (N 0 1)) (K.add (K.mul (M 2 1) (N 1 1)) (K.add (K.mul (M 2 2) (N 2 1)) K.zero)))))) = (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))) (K.add (K.mul (N 0 1) (N 1 2)) (K.neg (K.mul (N 0 2) (N 1 1))))) (K.add (K.mul (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))) (K.add (K.mul (N 0 1) (N 2 2)) (K.neg (K.mul (N 0 2) (N 2 1))))) (K.add (K.mul (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))) (K.add (K.mul (N 1 1) (N 2 2)) (K.neg (K.mul (N 1 2) (N 2 1))))) K.zero)))
  lib_ring

/-- **∧²(MN) = ∧²M ∧²N.** -/
theorem ext2_mul (i j : Nat) (hi : i < 3) (hj : j < 3) :
    ext2 K (mmul (toSemi K) 3 M N) i j = mmul (toSemi K) 3 (ext2 K M) (ext2 K N) i j := by
  rcases LibSym2.three i hi with rfl | rfl | rfl <;> rcases LibSym2.three j hj with rfl | rfl | rfl
  · exact mul_0_0 K M N
  · exact mul_0_1 K M N
  · exact mul_0_2 K M N
  · exact mul_1_0 K M N
  · exact mul_1_1 K M N
  · exact mul_1_2 K M N
  · exact mul_2_0 K M N
  · exact mul_2_1 K M N
  · exact mul_2_2 K M N

end LibExt2Three

#print axioms LibExt2Three.tr_ext2
#print axioms LibExt2Three.ext2_mul

#print axioms LibExt2Three.mul_0_0
#print axioms LibExt2Three.mul_0_1
#print axioms LibExt2Three.mul_0_2
#print axioms LibExt2Three.mul_1_0
#print axioms LibExt2Three.mul_1_1
#print axioms LibExt2Three.mul_1_2
#print axioms LibExt2Three.mul_2_0
#print axioms LibExt2Three.mul_2_1
#print axioms LibExt2Three.mul_2_2

/-
  lib/TensorSq3Psum.lean — T46 shared library, cycle 596 (G315): traces of powers of the 3×3 tensor square.

  Any commutative ring, M any 3×3:
    qp            QP = I (P, Q of TensorSq3)
    tensor_sq3_psum   tr(M⊗M)^k = tr(∧²M)^k + tr(Sym²M)^k          (BlockSim.block_sim_psum)
  Lean 4 core only, no axioms.
-/
import lib.FunctorLin

namespace LibTensorSq3Psum
open DetChain LibRing LibSum LibSemi LibMat LibDet LibKron LibKronDetGen LibTensorSq3

variable {R : Type} (K : CRing R)

theorem qp_0_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 0 = idM K 0 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_0_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 1 = idM K 0 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 2 = idM K 0 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 3 = idM K 0 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 4 = idM K 0 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 5 = idM K 0 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 6 = idM K 0 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 7 = idM K 0 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_0_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 0 8 = idM K 0 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 0 = idM K 1 0 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 1 = idM K 1 1 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_1_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 2 = idM K 1 2 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 3 = idM K 1 3 := by
  show (K.add (K.mul K.one (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 4 = idM K 1 4 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 5 = idM K 1 5 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 6 = idM K 1 6 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 7 = idM K 1 7 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_1_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 1 8 = idM K 1 8 := by
  show (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 0 = idM K 2 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 1 = idM K 2 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 2 = idM K 2 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_2_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 3 = idM K 2 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 4 = idM K 2 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 5 = idM K 2 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 6 = idM K 2 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 7 = idM K 2 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_2_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 2 8 = idM K 2 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 0 = idM K 3 0 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 1 = idM K 3 1 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 2 = idM K 3 2 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 3 = idM K 3 3 := by
  show (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_3_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 4 = idM K 3 4 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 5 = idM K 3 5 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 6 = idM K 3 6 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 7 = idM K 3 7 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_3_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 3 8 = idM K 3 8 := by
  show (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 0 = idM K 4 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 1 = idM K 4 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 2 = idM K 4 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 3 = idM K 4 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 4 = idM K 4 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_4_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 5 = idM K 4 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 6 = idM K 4 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 7 = idM K 4 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_4_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 4 8 = idM K 4 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 0 = idM K 5 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 1 = idM K 5 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 2 = idM K 5 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 3 = idM K 5 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 4 = idM K 5 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 5 = idM K 5 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_5_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 6 = idM K 5 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 7 = idM K 5 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_5_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 5 8 = idM K 5 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 0 = idM K 6 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 1 = idM K 6 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 2 = idM K 6 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 3 = idM K 6 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 4 = idM K 6 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 5 = idM K 6 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 6 = idM K 6 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_6_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 7 = idM K 6 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_6_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 6 8 = idM K 6 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 0 = idM K 7 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 1 = idM K 7 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 2 = idM K 7 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 3 = idM K 7 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 4 = idM K 7 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 5 = idM K 7 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 6 = idM K 7 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_7_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 7 = idM K 7 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) K.zero))))))))) = K.one; lib_ring
theorem qp_7_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 7 8 = idM K 7 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul (K.neg K.one) K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_0 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 0 = idM K 8 0 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_1 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 1 = idM K 8 1 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_2 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 2 = idM K 8 2 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_3 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 3 = idM K 8 3 := by
  show (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_4 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 4 = idM K 8 4 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_5 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 5 = idM K 8 5 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_6 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 6 = idM K 8 6 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_7 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 7 = idM K 8 7 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero (K.neg K.one)) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.one) (K.add (K.mul K.one K.zero) K.zero))))))))) = K.zero; lib_ring
theorem qp_8_8 : mmul (toSemi K) 9 (Qt K) (Pt K) 8 8 = idM K 8 8 := by
  show (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.zero K.zero) (K.add (K.mul K.one K.one) K.zero))))))))) = K.one; lib_ring

theorem qp (i j : Nat) (hi : i < 3 + 6) (hj : j < 3 + 6) : mmul (toSemi K) (3 + 6) (Qt K) (Pt K) i j = idM K i j := by
  rcases LibSym22.nine i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibSym22.nine j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qp_0_0 K
  · exact qp_0_1 K
  · exact qp_0_2 K
  · exact qp_0_3 K
  · exact qp_0_4 K
  · exact qp_0_5 K
  · exact qp_0_6 K
  · exact qp_0_7 K
  · exact qp_0_8 K
  · exact qp_1_0 K
  · exact qp_1_1 K
  · exact qp_1_2 K
  · exact qp_1_3 K
  · exact qp_1_4 K
  · exact qp_1_5 K
  · exact qp_1_6 K
  · exact qp_1_7 K
  · exact qp_1_8 K
  · exact qp_2_0 K
  · exact qp_2_1 K
  · exact qp_2_2 K
  · exact qp_2_3 K
  · exact qp_2_4 K
  · exact qp_2_5 K
  · exact qp_2_6 K
  · exact qp_2_7 K
  · exact qp_2_8 K
  · exact qp_3_0 K
  · exact qp_3_1 K
  · exact qp_3_2 K
  · exact qp_3_3 K
  · exact qp_3_4 K
  · exact qp_3_5 K
  · exact qp_3_6 K
  · exact qp_3_7 K
  · exact qp_3_8 K
  · exact qp_4_0 K
  · exact qp_4_1 K
  · exact qp_4_2 K
  · exact qp_4_3 K
  · exact qp_4_4 K
  · exact qp_4_5 K
  · exact qp_4_6 K
  · exact qp_4_7 K
  · exact qp_4_8 K
  · exact qp_5_0 K
  · exact qp_5_1 K
  · exact qp_5_2 K
  · exact qp_5_3 K
  · exact qp_5_4 K
  · exact qp_5_5 K
  · exact qp_5_6 K
  · exact qp_5_7 K
  · exact qp_5_8 K
  · exact qp_6_0 K
  · exact qp_6_1 K
  · exact qp_6_2 K
  · exact qp_6_3 K
  · exact qp_6_4 K
  · exact qp_6_5 K
  · exact qp_6_6 K
  · exact qp_6_7 K
  · exact qp_6_8 K
  · exact qp_7_0 K
  · exact qp_7_1 K
  · exact qp_7_2 K
  · exact qp_7_3 K
  · exact qp_7_4 K
  · exact qp_7_5 K
  · exact qp_7_6 K
  · exact qp_7_7 K
  · exact qp_7_8 K
  · exact qp_8_0 K
  · exact qp_8_1 K
  · exact qp_8_2 K
  · exact qp_8_3 K
  · exact qp_8_4 K
  · exact qp_8_5 K
  · exact qp_8_6 K
  · exact qp_8_7 K
  · exact qp_8_8 K

/-- **tr(M⊗M)^k = tr(∧²M)^k + tr(Sym²M)^k.** -/
theorem tensor_sq3_psum (M : Nat → Nat → R) (k : Nat) :
    trace (toSemi K) (3 + 6) (mpow (toSemi K) (3 + 6) (MM K M) k)
      = K.add (trace (toSemi K) 3 (mpow (toSemi K) 3 (LibExt2Three.ext2 K M) k)) (trace (toSemi K) 6 (mpow (toSemi K) 6 (LibSym2Three.sym2 K M) k)) :=
  LibBlockSim.block_sim_psum K 3 6 (MM K M) (Pt K) (Qt K) (LibExt2Three.ext2 K M) (LibSym2Three.sym2 K M) (pq K) (low K M) (hx K M) (hy K M) (qp K) k

end LibTensorSq3Psum

#print axioms LibTensorSq3Psum.qp
#print axioms LibTensorSq3Psum.tensor_sq3_psum

#print axioms LibTensorSq3Psum.qp_0_0
#print axioms LibTensorSq3Psum.qp_0_1
#print axioms LibTensorSq3Psum.qp_0_2
#print axioms LibTensorSq3Psum.qp_0_3
#print axioms LibTensorSq3Psum.qp_0_4
#print axioms LibTensorSq3Psum.qp_0_5
#print axioms LibTensorSq3Psum.qp_0_6
#print axioms LibTensorSq3Psum.qp_0_7
#print axioms LibTensorSq3Psum.qp_0_8
#print axioms LibTensorSq3Psum.qp_1_0
#print axioms LibTensorSq3Psum.qp_1_1
#print axioms LibTensorSq3Psum.qp_1_2
#print axioms LibTensorSq3Psum.qp_1_3
#print axioms LibTensorSq3Psum.qp_1_4
#print axioms LibTensorSq3Psum.qp_1_5
#print axioms LibTensorSq3Psum.qp_1_6
#print axioms LibTensorSq3Psum.qp_1_7
#print axioms LibTensorSq3Psum.qp_1_8
#print axioms LibTensorSq3Psum.qp_2_0
#print axioms LibTensorSq3Psum.qp_2_1
#print axioms LibTensorSq3Psum.qp_2_2
#print axioms LibTensorSq3Psum.qp_2_3
#print axioms LibTensorSq3Psum.qp_2_4
#print axioms LibTensorSq3Psum.qp_2_5
#print axioms LibTensorSq3Psum.qp_2_6
#print axioms LibTensorSq3Psum.qp_2_7
#print axioms LibTensorSq3Psum.qp_2_8
#print axioms LibTensorSq3Psum.qp_3_0
#print axioms LibTensorSq3Psum.qp_3_1
#print axioms LibTensorSq3Psum.qp_3_2
#print axioms LibTensorSq3Psum.qp_3_3
#print axioms LibTensorSq3Psum.qp_3_4
#print axioms LibTensorSq3Psum.qp_3_5
#print axioms LibTensorSq3Psum.qp_3_6
#print axioms LibTensorSq3Psum.qp_3_7
#print axioms LibTensorSq3Psum.qp_3_8
#print axioms LibTensorSq3Psum.qp_4_0
#print axioms LibTensorSq3Psum.qp_4_1
#print axioms LibTensorSq3Psum.qp_4_2
#print axioms LibTensorSq3Psum.qp_4_3
#print axioms LibTensorSq3Psum.qp_4_4
#print axioms LibTensorSq3Psum.qp_4_5
#print axioms LibTensorSq3Psum.qp_4_6
#print axioms LibTensorSq3Psum.qp_4_7
#print axioms LibTensorSq3Psum.qp_4_8
#print axioms LibTensorSq3Psum.qp_5_0
#print axioms LibTensorSq3Psum.qp_5_1
#print axioms LibTensorSq3Psum.qp_5_2
#print axioms LibTensorSq3Psum.qp_5_3
#print axioms LibTensorSq3Psum.qp_5_4
#print axioms LibTensorSq3Psum.qp_5_5
#print axioms LibTensorSq3Psum.qp_5_6
#print axioms LibTensorSq3Psum.qp_5_7
#print axioms LibTensorSq3Psum.qp_5_8
#print axioms LibTensorSq3Psum.qp_6_0
#print axioms LibTensorSq3Psum.qp_6_1
#print axioms LibTensorSq3Psum.qp_6_2
#print axioms LibTensorSq3Psum.qp_6_3
#print axioms LibTensorSq3Psum.qp_6_4
#print axioms LibTensorSq3Psum.qp_6_5
#print axioms LibTensorSq3Psum.qp_6_6
#print axioms LibTensorSq3Psum.qp_6_7
#print axioms LibTensorSq3Psum.qp_6_8
#print axioms LibTensorSq3Psum.qp_7_0
#print axioms LibTensorSq3Psum.qp_7_1
#print axioms LibTensorSq3Psum.qp_7_2
#print axioms LibTensorSq3Psum.qp_7_3
#print axioms LibTensorSq3Psum.qp_7_4
#print axioms LibTensorSq3Psum.qp_7_5
#print axioms LibTensorSq3Psum.qp_7_6
#print axioms LibTensorSq3Psum.qp_7_7
#print axioms LibTensorSq3Psum.qp_7_8
#print axioms LibTensorSq3Psum.qp_8_0
#print axioms LibTensorSq3Psum.qp_8_1
#print axioms LibTensorSq3Psum.qp_8_2
#print axioms LibTensorSq3Psum.qp_8_3
#print axioms LibTensorSq3Psum.qp_8_4
#print axioms LibTensorSq3Psum.qp_8_5
#print axioms LibTensorSq3Psum.qp_8_6
#print axioms LibTensorSq3Psum.qp_8_7
#print axioms LibTensorSq3Psum.qp_8_8

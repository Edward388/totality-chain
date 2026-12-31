/-
  lib/Sym2FourPow.lean — T46 shared library, cycle 609 (G334): Sym² (4×4) and powers.

  Any commutative ring, M any 4×4:
    sym2_id      Sym²(I) = I (100 entries)
    sym2_pow4    Sym²(M^k) = (Sym²M)^k
  Lean 4 core only, no axioms.
-/
import lib.Ext2Adj3

namespace LibSym2FourPow
open DetChain LibRing LibSum LibSemi LibMat LibDet

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem sid_0_0 : LibSym2Four.sym2 K (ident (toSemi K)) 0 0 = idM K 0 0 := by
  show (K.mul K.one K.one) = K.one; lib_ring
theorem sid_0_1 : LibSym2Four.sym2 K (ident (toSemi K)) 0 1 = idM K 0 1 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_0_2 : LibSym2Four.sym2 K (ident (toSemi K)) 0 2 = idM K 0 2 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_0_3 : LibSym2Four.sym2 K (ident (toSemi K)) 0 3 = idM K 0 3 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_0_4 : LibSym2Four.sym2 K (ident (toSemi K)) 0 4 = idM K 0 4 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_5 : LibSym2Four.sym2 K (ident (toSemi K)) 0 5 = idM K 0 5 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_6 : LibSym2Four.sym2 K (ident (toSemi K)) 0 6 = idM K 0 6 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_7 : LibSym2Four.sym2 K (ident (toSemi K)) 0 7 = idM K 0 7 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_8 : LibSym2Four.sym2 K (ident (toSemi K)) 0 8 = idM K 0 8 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_9 : LibSym2Four.sym2 K (ident (toSemi K)) 0 9 = idM K 0 9 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_1_0 : LibSym2Four.sym2 K (ident (toSemi K)) 1 0 = idM K 1 0 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_1_1 : LibSym2Four.sym2 K (ident (toSemi K)) 1 1 = idM K 1 1 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_1_2 : LibSym2Four.sym2 K (ident (toSemi K)) 1 2 = idM K 1 2 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_1_3 : LibSym2Four.sym2 K (ident (toSemi K)) 1 3 = idM K 1 3 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_1_4 : LibSym2Four.sym2 K (ident (toSemi K)) 1 4 = idM K 1 4 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_1_5 : LibSym2Four.sym2 K (ident (toSemi K)) 1 5 = idM K 1 5 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_1_6 : LibSym2Four.sym2 K (ident (toSemi K)) 1 6 = idM K 1 6 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_1_7 : LibSym2Four.sym2 K (ident (toSemi K)) 1 7 = idM K 1 7 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_1_8 : LibSym2Four.sym2 K (ident (toSemi K)) 1 8 = idM K 1 8 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_1_9 : LibSym2Four.sym2 K (ident (toSemi K)) 1 9 = idM K 1 9 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_0 : LibSym2Four.sym2 K (ident (toSemi K)) 2 0 = idM K 2 0 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_2_1 : LibSym2Four.sym2 K (ident (toSemi K)) 2 1 = idM K 2 1 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_2 : LibSym2Four.sym2 K (ident (toSemi K)) 2 2 = idM K 2 2 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_2_3 : LibSym2Four.sym2 K (ident (toSemi K)) 2 3 = idM K 2 3 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_4 : LibSym2Four.sym2 K (ident (toSemi K)) 2 4 = idM K 2 4 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_5 : LibSym2Four.sym2 K (ident (toSemi K)) 2 5 = idM K 2 5 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_6 : LibSym2Four.sym2 K (ident (toSemi K)) 2 6 = idM K 2 6 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_7 : LibSym2Four.sym2 K (ident (toSemi K)) 2 7 = idM K 2 7 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_2_8 : LibSym2Four.sym2 K (ident (toSemi K)) 2 8 = idM K 2 8 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_2_9 : LibSym2Four.sym2 K (ident (toSemi K)) 2 9 = idM K 2 9 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_0 : LibSym2Four.sym2 K (ident (toSemi K)) 3 0 = idM K 3 0 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_3_1 : LibSym2Four.sym2 K (ident (toSemi K)) 3 1 = idM K 3 1 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_2 : LibSym2Four.sym2 K (ident (toSemi K)) 3 2 = idM K 3 2 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_3 : LibSym2Four.sym2 K (ident (toSemi K)) 3 3 = idM K 3 3 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_3_4 : LibSym2Four.sym2 K (ident (toSemi K)) 3 4 = idM K 3 4 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_5 : LibSym2Four.sym2 K (ident (toSemi K)) 3 5 = idM K 3 5 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_6 : LibSym2Four.sym2 K (ident (toSemi K)) 3 6 = idM K 3 6 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_7 : LibSym2Four.sym2 K (ident (toSemi K)) 3 7 = idM K 3 7 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_8 : LibSym2Four.sym2 K (ident (toSemi K)) 3 8 = idM K 3 8 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_3_9 : LibSym2Four.sym2 K (ident (toSemi K)) 3 9 = idM K 3 9 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_4_0 : LibSym2Four.sym2 K (ident (toSemi K)) 4 0 = idM K 4 0 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_4_1 : LibSym2Four.sym2 K (ident (toSemi K)) 4 1 = idM K 4 1 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_4_2 : LibSym2Four.sym2 K (ident (toSemi K)) 4 2 = idM K 4 2 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_4_3 : LibSym2Four.sym2 K (ident (toSemi K)) 4 3 = idM K 4 3 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_4_4 : LibSym2Four.sym2 K (ident (toSemi K)) 4 4 = idM K 4 4 := by
  show (K.mul K.one K.one) = K.one; lib_ring
theorem sid_4_5 : LibSym2Four.sym2 K (ident (toSemi K)) 4 5 = idM K 4 5 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_4_6 : LibSym2Four.sym2 K (ident (toSemi K)) 4 6 = idM K 4 6 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_4_7 : LibSym2Four.sym2 K (ident (toSemi K)) 4 7 = idM K 4 7 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_4_8 : LibSym2Four.sym2 K (ident (toSemi K)) 4 8 = idM K 4 8 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_4_9 : LibSym2Four.sym2 K (ident (toSemi K)) 4 9 = idM K 4 9 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_5_0 : LibSym2Four.sym2 K (ident (toSemi K)) 5 0 = idM K 5 0 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_5_1 : LibSym2Four.sym2 K (ident (toSemi K)) 5 1 = idM K 5 1 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_5_2 : LibSym2Four.sym2 K (ident (toSemi K)) 5 2 = idM K 5 2 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_5_3 : LibSym2Four.sym2 K (ident (toSemi K)) 5 3 = idM K 5 3 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_5_4 : LibSym2Four.sym2 K (ident (toSemi K)) 5 4 = idM K 5 4 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_5_5 : LibSym2Four.sym2 K (ident (toSemi K)) 5 5 = idM K 5 5 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_5_6 : LibSym2Four.sym2 K (ident (toSemi K)) 5 6 = idM K 5 6 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_5_7 : LibSym2Four.sym2 K (ident (toSemi K)) 5 7 = idM K 5 7 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_5_8 : LibSym2Four.sym2 K (ident (toSemi K)) 5 8 = idM K 5 8 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_5_9 : LibSym2Four.sym2 K (ident (toSemi K)) 5 9 = idM K 5 9 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_0 : LibSym2Four.sym2 K (ident (toSemi K)) 6 0 = idM K 6 0 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_1 : LibSym2Four.sym2 K (ident (toSemi K)) 6 1 = idM K 6 1 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_6_2 : LibSym2Four.sym2 K (ident (toSemi K)) 6 2 = idM K 6 2 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_3 : LibSym2Four.sym2 K (ident (toSemi K)) 6 3 = idM K 6 3 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_4 : LibSym2Four.sym2 K (ident (toSemi K)) 6 4 = idM K 6 4 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_6_5 : LibSym2Four.sym2 K (ident (toSemi K)) 6 5 = idM K 6 5 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_6 : LibSym2Four.sym2 K (ident (toSemi K)) 6 6 = idM K 6 6 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_6_7 : LibSym2Four.sym2 K (ident (toSemi K)) 6 7 = idM K 6 7 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_8 : LibSym2Four.sym2 K (ident (toSemi K)) 6 8 = idM K 6 8 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_6_9 : LibSym2Four.sym2 K (ident (toSemi K)) 6 9 = idM K 6 9 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_7_0 : LibSym2Four.sym2 K (ident (toSemi K)) 7 0 = idM K 7 0 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_7_1 : LibSym2Four.sym2 K (ident (toSemi K)) 7 1 = idM K 7 1 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_7_2 : LibSym2Four.sym2 K (ident (toSemi K)) 7 2 = idM K 7 2 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_7_3 : LibSym2Four.sym2 K (ident (toSemi K)) 7 3 = idM K 7 3 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_7_4 : LibSym2Four.sym2 K (ident (toSemi K)) 7 4 = idM K 7 4 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_7_5 : LibSym2Four.sym2 K (ident (toSemi K)) 7 5 = idM K 7 5 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_7_6 : LibSym2Four.sym2 K (ident (toSemi K)) 7 6 = idM K 7 6 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_7_7 : LibSym2Four.sym2 K (ident (toSemi K)) 7 7 = idM K 7 7 := by
  show (K.mul K.one K.one) = K.one; lib_ring
theorem sid_7_8 : LibSym2Four.sym2 K (ident (toSemi K)) 7 8 = idM K 7 8 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_7_9 : LibSym2Four.sym2 K (ident (toSemi K)) 7 9 = idM K 7 9 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_8_0 : LibSym2Four.sym2 K (ident (toSemi K)) 8 0 = idM K 8 0 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_8_1 : LibSym2Four.sym2 K (ident (toSemi K)) 8 1 = idM K 8 1 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_8_2 : LibSym2Four.sym2 K (ident (toSemi K)) 8 2 = idM K 8 2 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_8_3 : LibSym2Four.sym2 K (ident (toSemi K)) 8 3 = idM K 8 3 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_8_4 : LibSym2Four.sym2 K (ident (toSemi K)) 8 4 = idM K 8 4 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_8_5 : LibSym2Four.sym2 K (ident (toSemi K)) 8 5 = idM K 8 5 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_8_6 : LibSym2Four.sym2 K (ident (toSemi K)) 8 6 = idM K 8 6 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_8_7 : LibSym2Four.sym2 K (ident (toSemi K)) 8 7 = idM K 8 7 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_8_8 : LibSym2Four.sym2 K (ident (toSemi K)) 8 8 = idM K 8 8 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_8_9 : LibSym2Four.sym2 K (ident (toSemi K)) 8 9 = idM K 8 9 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_9_0 : LibSym2Four.sym2 K (ident (toSemi K)) 9 0 = idM K 9 0 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_9_1 : LibSym2Four.sym2 K (ident (toSemi K)) 9 1 = idM K 9 1 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_9_2 : LibSym2Four.sym2 K (ident (toSemi K)) 9 2 = idM K 9 2 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_9_3 : LibSym2Four.sym2 K (ident (toSemi K)) 9 3 = idM K 9 3 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_9_4 : LibSym2Four.sym2 K (ident (toSemi K)) 9 4 = idM K 9 4 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_9_5 : LibSym2Four.sym2 K (ident (toSemi K)) 9 5 = idM K 9 5 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_9_6 : LibSym2Four.sym2 K (ident (toSemi K)) 9 6 = idM K 9 6 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_9_7 : LibSym2Four.sym2 K (ident (toSemi K)) 9 7 = idM K 9 7 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_9_8 : LibSym2Four.sym2 K (ident (toSemi K)) 9 8 = idM K 9 8 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_9_9 : LibSym2Four.sym2 K (ident (toSemi K)) 9 9 = idM K 9 9 := by
  show (K.mul K.one K.one) = K.one; lib_ring

theorem sym2_id (i j : Nat) (hi : i < 10) (hj : j < 10) : LibSym2Four.sym2 K (ident (toSemi K)) i j = idM K i j := by
  rcases LibSym2Four.ten i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibSym2Four.ten j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sid_0_0 K
  · exact sid_0_1 K
  · exact sid_0_2 K
  · exact sid_0_3 K
  · exact sid_0_4 K
  · exact sid_0_5 K
  · exact sid_0_6 K
  · exact sid_0_7 K
  · exact sid_0_8 K
  · exact sid_0_9 K
  · exact sid_1_0 K
  · exact sid_1_1 K
  · exact sid_1_2 K
  · exact sid_1_3 K
  · exact sid_1_4 K
  · exact sid_1_5 K
  · exact sid_1_6 K
  · exact sid_1_7 K
  · exact sid_1_8 K
  · exact sid_1_9 K
  · exact sid_2_0 K
  · exact sid_2_1 K
  · exact sid_2_2 K
  · exact sid_2_3 K
  · exact sid_2_4 K
  · exact sid_2_5 K
  · exact sid_2_6 K
  · exact sid_2_7 K
  · exact sid_2_8 K
  · exact sid_2_9 K
  · exact sid_3_0 K
  · exact sid_3_1 K
  · exact sid_3_2 K
  · exact sid_3_3 K
  · exact sid_3_4 K
  · exact sid_3_5 K
  · exact sid_3_6 K
  · exact sid_3_7 K
  · exact sid_3_8 K
  · exact sid_3_9 K
  · exact sid_4_0 K
  · exact sid_4_1 K
  · exact sid_4_2 K
  · exact sid_4_3 K
  · exact sid_4_4 K
  · exact sid_4_5 K
  · exact sid_4_6 K
  · exact sid_4_7 K
  · exact sid_4_8 K
  · exact sid_4_9 K
  · exact sid_5_0 K
  · exact sid_5_1 K
  · exact sid_5_2 K
  · exact sid_5_3 K
  · exact sid_5_4 K
  · exact sid_5_5 K
  · exact sid_5_6 K
  · exact sid_5_7 K
  · exact sid_5_8 K
  · exact sid_5_9 K
  · exact sid_6_0 K
  · exact sid_6_1 K
  · exact sid_6_2 K
  · exact sid_6_3 K
  · exact sid_6_4 K
  · exact sid_6_5 K
  · exact sid_6_6 K
  · exact sid_6_7 K
  · exact sid_6_8 K
  · exact sid_6_9 K
  · exact sid_7_0 K
  · exact sid_7_1 K
  · exact sid_7_2 K
  · exact sid_7_3 K
  · exact sid_7_4 K
  · exact sid_7_5 K
  · exact sid_7_6 K
  · exact sid_7_7 K
  · exact sid_7_8 K
  · exact sid_7_9 K
  · exact sid_8_0 K
  · exact sid_8_1 K
  · exact sid_8_2 K
  · exact sid_8_3 K
  · exact sid_8_4 K
  · exact sid_8_5 K
  · exact sid_8_6 K
  · exact sid_8_7 K
  · exact sid_8_8 K
  · exact sid_8_9 K
  · exact sid_9_0 K
  · exact sid_9_1 K
  · exact sid_9_2 K
  · exact sid_9_3 K
  · exact sid_9_4 K
  · exact sid_9_5 K
  · exact sid_9_6 K
  · exact sid_9_7 K
  · exact sid_9_8 K
  · exact sid_9_9 K

theorem sym2_pow4 : ∀ k i j, i < 10 → j < 10 →
    LibSym2Four.sym2 K (mpow (toSemi K) 4 M k) i j = mpow (toSemi K) 10 (LibSym2Four.sym2 K M) k i j
  | 0, i, j, hi, hj => sym2_id K i j hi hj
  | k + 1, i, j, hi, hj => by
    show LibSym2Four.sym2 K (mmul (toSemi K) 4 (mpow (toSemi K) 4 M k) M) i j = mmul (toSemi K) 10 (mpow (toSemi K) 10 (LibSym2Four.sym2 K M) k) (LibSym2Four.sym2 K M) i j
    refine (LibSym2Four.sym2_mul K (mpow (toSemi K) 4 M k) M i j hi hj).trans ?_
    exact LibAdj.mmul_congr_l K 10 _ _ _ i j (fun l hl => sym2_pow4 k i l hi hl)

end LibSym2FourPow

#print axioms LibSym2FourPow.sym2_pow4

#print axioms LibSym2FourPow.sid_0_0
#print axioms LibSym2FourPow.sid_0_1
#print axioms LibSym2FourPow.sid_0_2
#print axioms LibSym2FourPow.sid_0_3
#print axioms LibSym2FourPow.sid_0_4
#print axioms LibSym2FourPow.sid_0_5
#print axioms LibSym2FourPow.sid_0_6
#print axioms LibSym2FourPow.sid_0_7
#print axioms LibSym2FourPow.sid_0_8
#print axioms LibSym2FourPow.sid_0_9
#print axioms LibSym2FourPow.sid_1_0
#print axioms LibSym2FourPow.sid_1_1
#print axioms LibSym2FourPow.sid_1_2
#print axioms LibSym2FourPow.sid_1_3
#print axioms LibSym2FourPow.sid_1_4
#print axioms LibSym2FourPow.sid_1_5
#print axioms LibSym2FourPow.sid_1_6
#print axioms LibSym2FourPow.sid_1_7
#print axioms LibSym2FourPow.sid_1_8
#print axioms LibSym2FourPow.sid_1_9
#print axioms LibSym2FourPow.sid_2_0
#print axioms LibSym2FourPow.sid_2_1
#print axioms LibSym2FourPow.sid_2_2
#print axioms LibSym2FourPow.sid_2_3
#print axioms LibSym2FourPow.sid_2_4
#print axioms LibSym2FourPow.sid_2_5
#print axioms LibSym2FourPow.sid_2_6
#print axioms LibSym2FourPow.sid_2_7
#print axioms LibSym2FourPow.sid_2_8
#print axioms LibSym2FourPow.sid_2_9
#print axioms LibSym2FourPow.sid_3_0
#print axioms LibSym2FourPow.sid_3_1
#print axioms LibSym2FourPow.sid_3_2
#print axioms LibSym2FourPow.sid_3_3
#print axioms LibSym2FourPow.sid_3_4
#print axioms LibSym2FourPow.sid_3_5
#print axioms LibSym2FourPow.sid_3_6
#print axioms LibSym2FourPow.sid_3_7
#print axioms LibSym2FourPow.sid_3_8
#print axioms LibSym2FourPow.sid_3_9
#print axioms LibSym2FourPow.sid_4_0
#print axioms LibSym2FourPow.sid_4_1
#print axioms LibSym2FourPow.sid_4_2
#print axioms LibSym2FourPow.sid_4_3
#print axioms LibSym2FourPow.sid_4_4
#print axioms LibSym2FourPow.sid_4_5
#print axioms LibSym2FourPow.sid_4_6
#print axioms LibSym2FourPow.sid_4_7
#print axioms LibSym2FourPow.sid_4_8
#print axioms LibSym2FourPow.sid_4_9
#print axioms LibSym2FourPow.sid_5_0
#print axioms LibSym2FourPow.sid_5_1
#print axioms LibSym2FourPow.sid_5_2
#print axioms LibSym2FourPow.sid_5_3
#print axioms LibSym2FourPow.sid_5_4
#print axioms LibSym2FourPow.sid_5_5
#print axioms LibSym2FourPow.sid_5_6
#print axioms LibSym2FourPow.sid_5_7
#print axioms LibSym2FourPow.sid_5_8
#print axioms LibSym2FourPow.sid_5_9
#print axioms LibSym2FourPow.sid_6_0
#print axioms LibSym2FourPow.sid_6_1
#print axioms LibSym2FourPow.sid_6_2
#print axioms LibSym2FourPow.sid_6_3
#print axioms LibSym2FourPow.sid_6_4
#print axioms LibSym2FourPow.sid_6_5
#print axioms LibSym2FourPow.sid_6_6
#print axioms LibSym2FourPow.sid_6_7
#print axioms LibSym2FourPow.sid_6_8
#print axioms LibSym2FourPow.sid_6_9
#print axioms LibSym2FourPow.sid_7_0
#print axioms LibSym2FourPow.sid_7_1
#print axioms LibSym2FourPow.sid_7_2
#print axioms LibSym2FourPow.sid_7_3
#print axioms LibSym2FourPow.sid_7_4
#print axioms LibSym2FourPow.sid_7_5
#print axioms LibSym2FourPow.sid_7_6
#print axioms LibSym2FourPow.sid_7_7
#print axioms LibSym2FourPow.sid_7_8
#print axioms LibSym2FourPow.sid_7_9
#print axioms LibSym2FourPow.sid_8_0
#print axioms LibSym2FourPow.sid_8_1
#print axioms LibSym2FourPow.sid_8_2
#print axioms LibSym2FourPow.sid_8_3
#print axioms LibSym2FourPow.sid_8_4
#print axioms LibSym2FourPow.sid_8_5
#print axioms LibSym2FourPow.sid_8_6
#print axioms LibSym2FourPow.sid_8_7
#print axioms LibSym2FourPow.sid_8_8
#print axioms LibSym2FourPow.sid_8_9
#print axioms LibSym2FourPow.sid_9_0
#print axioms LibSym2FourPow.sid_9_1
#print axioms LibSym2FourPow.sid_9_2
#print axioms LibSym2FourPow.sid_9_3
#print axioms LibSym2FourPow.sid_9_4
#print axioms LibSym2FourPow.sid_9_5
#print axioms LibSym2FourPow.sid_9_6
#print axioms LibSym2FourPow.sid_9_7
#print axioms LibSym2FourPow.sid_9_8
#print axioms LibSym2FourPow.sid_9_9
#print axioms LibSym2FourPow.sym2_id

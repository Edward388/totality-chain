/-
  lib/FunctorPow.lean — T46 shared library, cycle 590 (G312, G313): the functors ∧², Sym² and powers (commuting with base change).

  Any commutative ring:
    ext2_pow4    4×4: ∧²(M^k) = (∧²M)^k        (induction via Ext2Four.ext2_mul)
    sym2_pow3    3×3: Sym²(M^k) = (Sym²M)^k    (induction via Sym2Three.sym2_mul)
  (So L(∧²(M^k)) = L((∧²M)^k) — base change commutes with exterior and symmetric squares.)
  Lean 4 core only, no axioms.
-/
import lib.Sym2Three

namespace LibFunctorPow
open DetChain LibRing LibSum LibSemi LibMat LibDet

variable {R : Type} (K : CRing R) (M : Nat → Nat → R)

theorem eid_0_0 : LibExt2Four.ext2 K (ident (toSemi K)) 0 0 = idM K 0 0 := by
  show (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.one; lib_ring
theorem eid_0_1 : LibExt2Four.ext2 K (ident (toSemi K)) 0 1 = idM K 0 1 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_0_2 : LibExt2Four.ext2 K (ident (toSemi K)) 0 2 = idM K 0 2 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_0_3 : LibExt2Four.ext2 K (ident (toSemi K)) 0 3 = idM K 0 3 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.one))) = K.zero; lib_ring
theorem eid_0_4 : LibExt2Four.ext2 K (ident (toSemi K)) 0 4 = idM K 0 4 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.one))) = K.zero; lib_ring
theorem eid_0_5 : LibExt2Four.ext2 K (ident (toSemi K)) 0 5 = idM K 0 5 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_1_0 : LibExt2Four.ext2 K (ident (toSemi K)) 1 0 = idM K 1 0 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_1_1 : LibExt2Four.ext2 K (ident (toSemi K)) 1 1 = idM K 1 1 := by
  show (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.one; lib_ring
theorem eid_1_2 : LibExt2Four.ext2 K (ident (toSemi K)) 1 2 = idM K 1 2 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_1_3 : LibExt2Four.ext2 K (ident (toSemi K)) 1 3 = idM K 1 3 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_1_4 : LibExt2Four.ext2 K (ident (toSemi K)) 1 4 = idM K 1 4 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_1_5 : LibExt2Four.ext2 K (ident (toSemi K)) 1 5 = idM K 1 5 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.one))) = K.zero; lib_ring
theorem eid_2_0 : LibExt2Four.ext2 K (ident (toSemi K)) 2 0 = idM K 2 0 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_2_1 : LibExt2Four.ext2 K (ident (toSemi K)) 2 1 = idM K 2 1 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_2_2 : LibExt2Four.ext2 K (ident (toSemi K)) 2 2 = idM K 2 2 := by
  show (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.one; lib_ring
theorem eid_2_3 : LibExt2Four.ext2 K (ident (toSemi K)) 2 3 = idM K 2 3 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_2_4 : LibExt2Four.ext2 K (ident (toSemi K)) 2 4 = idM K 2 4 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_2_5 : LibExt2Four.ext2 K (ident (toSemi K)) 2 5 = idM K 2 5 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_3_0 : LibExt2Four.ext2 K (ident (toSemi K)) 3 0 = idM K 3 0 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.one K.zero))) = K.zero; lib_ring
theorem eid_3_1 : LibExt2Four.ext2 K (ident (toSemi K)) 3 1 = idM K 3 1 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_3_2 : LibExt2Four.ext2 K (ident (toSemi K)) 3 2 = idM K 3 2 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_3_3 : LibExt2Four.ext2 K (ident (toSemi K)) 3 3 = idM K 3 3 := by
  show (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.one; lib_ring
theorem eid_3_4 : LibExt2Four.ext2 K (ident (toSemi K)) 3 4 = idM K 3 4 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_3_5 : LibExt2Four.ext2 K (ident (toSemi K)) 3 5 = idM K 3 5 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.one))) = K.zero; lib_ring
theorem eid_4_0 : LibExt2Four.ext2 K (ident (toSemi K)) 4 0 = idM K 4 0 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.one K.zero))) = K.zero; lib_ring
theorem eid_4_1 : LibExt2Four.ext2 K (ident (toSemi K)) 4 1 = idM K 4 1 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_4_2 : LibExt2Four.ext2 K (ident (toSemi K)) 4 2 = idM K 4 2 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_4_3 : LibExt2Four.ext2 K (ident (toSemi K)) 4 3 = idM K 4 3 := by
  show (K.add (K.mul K.one K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_4_4 : LibExt2Four.ext2 K (ident (toSemi K)) 4 4 = idM K 4 4 := by
  show (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.one; lib_ring
theorem eid_4_5 : LibExt2Four.ext2 K (ident (toSemi K)) 4 5 = idM K 4 5 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_5_0 : LibExt2Four.ext2 K (ident (toSemi K)) 5 0 = idM K 5 0 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_5_1 : LibExt2Four.ext2 K (ident (toSemi K)) 5 1 = idM K 5 1 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.one K.zero))) = K.zero; lib_ring
theorem eid_5_2 : LibExt2Four.ext2 K (ident (toSemi K)) 5 2 = idM K 5 2 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_5_3 : LibExt2Four.ext2 K (ident (toSemi K)) 5 3 = idM K 5 3 := by
  show (K.add (K.mul K.zero K.zero) (K.neg (K.mul K.one K.zero))) = K.zero; lib_ring
theorem eid_5_4 : LibExt2Four.ext2 K (ident (toSemi K)) 5 4 = idM K 5 4 := by
  show (K.add (K.mul K.zero K.one) (K.neg (K.mul K.zero K.zero))) = K.zero; lib_ring
theorem eid_5_5 : LibExt2Four.ext2 K (ident (toSemi K)) 5 5 = idM K 5 5 := by
  show (K.add (K.mul K.one K.one) (K.neg (K.mul K.zero K.zero))) = K.one; lib_ring

theorem ext2_id (i j : Nat) (hi : i < 6) (hj : j < 6) : LibExt2Four.ext2 K (ident (toSemi K)) i j = idM K i j := by
  rcases LibCGGen2.six i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibCGGen2.six j hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact eid_0_0 K
  · exact eid_0_1 K
  · exact eid_0_2 K
  · exact eid_0_3 K
  · exact eid_0_4 K
  · exact eid_0_5 K
  · exact eid_1_0 K
  · exact eid_1_1 K
  · exact eid_1_2 K
  · exact eid_1_3 K
  · exact eid_1_4 K
  · exact eid_1_5 K
  · exact eid_2_0 K
  · exact eid_2_1 K
  · exact eid_2_2 K
  · exact eid_2_3 K
  · exact eid_2_4 K
  · exact eid_2_5 K
  · exact eid_3_0 K
  · exact eid_3_1 K
  · exact eid_3_2 K
  · exact eid_3_3 K
  · exact eid_3_4 K
  · exact eid_3_5 K
  · exact eid_4_0 K
  · exact eid_4_1 K
  · exact eid_4_2 K
  · exact eid_4_3 K
  · exact eid_4_4 K
  · exact eid_4_5 K
  · exact eid_5_0 K
  · exact eid_5_1 K
  · exact eid_5_2 K
  · exact eid_5_3 K
  · exact eid_5_4 K
  · exact eid_5_5 K

theorem ext2_pow4 : ∀ k i j, i < 6 → j < 6 →
    LibExt2Four.ext2 K (mpow (toSemi K) 4 M k) i j = mpow (toSemi K) 6 (LibExt2Four.ext2 K M) k i j
  | 0, i, j, hi, hj => ext2_id K i j hi hj
  | k + 1, i, j, hi, hj => by
    show LibExt2Four.ext2 K (mmul (toSemi K) 4 (mpow (toSemi K) 4 M k) M) i j = mmul (toSemi K) 6 (mpow (toSemi K) 6 (LibExt2Four.ext2 K M) k) (LibExt2Four.ext2 K M) i j
    refine (LibExt2Four.ext2_mul K (mpow (toSemi K) 4 M k) M i j hi hj).trans ?_
    exact LibAdj.mmul_congr_l K 6 _ _ _ i j (fun l hl => ext2_pow4 k i l hi hl)

theorem sid_0_0 : LibSym2Three.sym2 K (ident (toSemi K)) 0 0 = idM K 0 0 := by
  show (K.mul K.one K.one) = K.one; lib_ring
theorem sid_0_1 : LibSym2Three.sym2 K (ident (toSemi K)) 0 1 = idM K 0 1 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_0_2 : LibSym2Three.sym2 K (ident (toSemi K)) 0 2 = idM K 0 2 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_0_3 : LibSym2Three.sym2 K (ident (toSemi K)) 0 3 = idM K 0 3 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_4 : LibSym2Three.sym2 K (ident (toSemi K)) 0 4 = idM K 0 4 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_0_5 : LibSym2Three.sym2 K (ident (toSemi K)) 0 5 = idM K 0 5 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_1_0 : LibSym2Three.sym2 K (ident (toSemi K)) 1 0 = idM K 1 0 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_1_1 : LibSym2Three.sym2 K (ident (toSemi K)) 1 1 = idM K 1 1 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_1_2 : LibSym2Three.sym2 K (ident (toSemi K)) 1 2 = idM K 1 2 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_1_3 : LibSym2Three.sym2 K (ident (toSemi K)) 1 3 = idM K 1 3 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_1_4 : LibSym2Three.sym2 K (ident (toSemi K)) 1 4 = idM K 1 4 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_1_5 : LibSym2Three.sym2 K (ident (toSemi K)) 1 5 = idM K 1 5 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_0 : LibSym2Three.sym2 K (ident (toSemi K)) 2 0 = idM K 2 0 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_2_1 : LibSym2Three.sym2 K (ident (toSemi K)) 2 1 = idM K 2 1 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_2 : LibSym2Three.sym2 K (ident (toSemi K)) 2 2 = idM K 2 2 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_2_3 : LibSym2Three.sym2 K (ident (toSemi K)) 2 3 = idM K 2 3 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_4 : LibSym2Three.sym2 K (ident (toSemi K)) 2 4 = idM K 2 4 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_2_5 : LibSym2Three.sym2 K (ident (toSemi K)) 2 5 = idM K 2 5 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_3_0 : LibSym2Three.sym2 K (ident (toSemi K)) 3 0 = idM K 3 0 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_3_1 : LibSym2Three.sym2 K (ident (toSemi K)) 3 1 = idM K 3 1 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_3_2 : LibSym2Three.sym2 K (ident (toSemi K)) 3 2 = idM K 3 2 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_3_3 : LibSym2Three.sym2 K (ident (toSemi K)) 3 3 = idM K 3 3 := by
  show (K.mul K.one K.one) = K.one; lib_ring
theorem sid_3_4 : LibSym2Three.sym2 K (ident (toSemi K)) 3 4 = idM K 3 4 := by
  show (K.mul K.one K.zero) = K.zero; lib_ring
theorem sid_3_5 : LibSym2Three.sym2 K (ident (toSemi K)) 3 5 = idM K 3 5 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_4_0 : LibSym2Three.sym2 K (ident (toSemi K)) 4 0 = idM K 4 0 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_4_1 : LibSym2Three.sym2 K (ident (toSemi K)) 4 1 = idM K 4 1 := by
  show (K.add (K.mul K.zero K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_4_2 : LibSym2Three.sym2 K (ident (toSemi K)) 4 2 = idM K 4 2 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.zero K.zero)) = K.zero; lib_ring
theorem sid_4_3 : LibSym2Three.sym2 K (ident (toSemi K)) 4 3 = idM K 4 3 := by
  show (K.add (K.mul K.one K.zero) (K.mul K.zero K.one)) = K.zero; lib_ring
theorem sid_4_4 : LibSym2Three.sym2 K (ident (toSemi K)) 4 4 = idM K 4 4 := by
  show (K.add (K.mul K.one K.one) (K.mul K.zero K.zero)) = K.one; lib_ring
theorem sid_4_5 : LibSym2Three.sym2 K (ident (toSemi K)) 4 5 = idM K 4 5 := by
  show (K.add (K.mul K.zero K.one) (K.mul K.one K.zero)) = K.zero; lib_ring
theorem sid_5_0 : LibSym2Three.sym2 K (ident (toSemi K)) 5 0 = idM K 5 0 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_5_1 : LibSym2Three.sym2 K (ident (toSemi K)) 5 1 = idM K 5 1 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_5_2 : LibSym2Three.sym2 K (ident (toSemi K)) 5 2 = idM K 5 2 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_5_3 : LibSym2Three.sym2 K (ident (toSemi K)) 5 3 = idM K 5 3 := by
  show (K.mul K.zero K.zero) = K.zero; lib_ring
theorem sid_5_4 : LibSym2Three.sym2 K (ident (toSemi K)) 5 4 = idM K 5 4 := by
  show (K.mul K.zero K.one) = K.zero; lib_ring
theorem sid_5_5 : LibSym2Three.sym2 K (ident (toSemi K)) 5 5 = idM K 5 5 := by
  show (K.mul K.one K.one) = K.one; lib_ring

theorem sym2_id (i j : Nat) (hi : i < 6) (hj : j < 6) : LibSym2Three.sym2 K (ident (toSemi K)) i j = idM K i j := by
  rcases LibCGGen2.six i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibCGGen2.six j hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sid_0_0 K
  · exact sid_0_1 K
  · exact sid_0_2 K
  · exact sid_0_3 K
  · exact sid_0_4 K
  · exact sid_0_5 K
  · exact sid_1_0 K
  · exact sid_1_1 K
  · exact sid_1_2 K
  · exact sid_1_3 K
  · exact sid_1_4 K
  · exact sid_1_5 K
  · exact sid_2_0 K
  · exact sid_2_1 K
  · exact sid_2_2 K
  · exact sid_2_3 K
  · exact sid_2_4 K
  · exact sid_2_5 K
  · exact sid_3_0 K
  · exact sid_3_1 K
  · exact sid_3_2 K
  · exact sid_3_3 K
  · exact sid_3_4 K
  · exact sid_3_5 K
  · exact sid_4_0 K
  · exact sid_4_1 K
  · exact sid_4_2 K
  · exact sid_4_3 K
  · exact sid_4_4 K
  · exact sid_4_5 K
  · exact sid_5_0 K
  · exact sid_5_1 K
  · exact sid_5_2 K
  · exact sid_5_3 K
  · exact sid_5_4 K
  · exact sid_5_5 K

theorem sym2_pow3 : ∀ k i j, i < 6 → j < 6 →
    LibSym2Three.sym2 K (mpow (toSemi K) 3 M k) i j = mpow (toSemi K) 6 (LibSym2Three.sym2 K M) k i j
  | 0, i, j, hi, hj => sym2_id K i j hi hj
  | k + 1, i, j, hi, hj => by
    show LibSym2Three.sym2 K (mmul (toSemi K) 3 (mpow (toSemi K) 3 M k) M) i j = mmul (toSemi K) 6 (mpow (toSemi K) 6 (LibSym2Three.sym2 K M) k) (LibSym2Three.sym2 K M) i j
    refine (LibSym2Three.sym2_mul K (mpow (toSemi K) 3 M k) M i j hi hj).trans ?_
    exact LibAdj.mmul_congr_l K 6 _ _ _ i j (fun l hl => sym2_pow3 k i l hi hl)

end LibFunctorPow

#print axioms LibFunctorPow.ext2_pow4
#print axioms LibFunctorPow.sym2_pow3

#print axioms LibFunctorPow.eid_0_0
#print axioms LibFunctorPow.eid_0_1
#print axioms LibFunctorPow.eid_0_2
#print axioms LibFunctorPow.eid_0_3
#print axioms LibFunctorPow.eid_0_4
#print axioms LibFunctorPow.eid_0_5
#print axioms LibFunctorPow.eid_1_0
#print axioms LibFunctorPow.eid_1_1
#print axioms LibFunctorPow.eid_1_2
#print axioms LibFunctorPow.eid_1_3
#print axioms LibFunctorPow.eid_1_4
#print axioms LibFunctorPow.eid_1_5
#print axioms LibFunctorPow.eid_2_0
#print axioms LibFunctorPow.eid_2_1
#print axioms LibFunctorPow.eid_2_2
#print axioms LibFunctorPow.eid_2_3
#print axioms LibFunctorPow.eid_2_4
#print axioms LibFunctorPow.eid_2_5
#print axioms LibFunctorPow.eid_3_0
#print axioms LibFunctorPow.eid_3_1
#print axioms LibFunctorPow.eid_3_2
#print axioms LibFunctorPow.eid_3_3
#print axioms LibFunctorPow.eid_3_4
#print axioms LibFunctorPow.eid_3_5
#print axioms LibFunctorPow.eid_4_0
#print axioms LibFunctorPow.eid_4_1
#print axioms LibFunctorPow.eid_4_2
#print axioms LibFunctorPow.eid_4_3
#print axioms LibFunctorPow.eid_4_4
#print axioms LibFunctorPow.eid_4_5
#print axioms LibFunctorPow.eid_5_0
#print axioms LibFunctorPow.eid_5_1
#print axioms LibFunctorPow.eid_5_2
#print axioms LibFunctorPow.eid_5_3
#print axioms LibFunctorPow.eid_5_4
#print axioms LibFunctorPow.eid_5_5
#print axioms LibFunctorPow.ext2_id
#print axioms LibFunctorPow.sid_0_0
#print axioms LibFunctorPow.sid_0_1
#print axioms LibFunctorPow.sid_0_2
#print axioms LibFunctorPow.sid_0_3
#print axioms LibFunctorPow.sid_0_4
#print axioms LibFunctorPow.sid_0_5
#print axioms LibFunctorPow.sid_1_0
#print axioms LibFunctorPow.sid_1_1
#print axioms LibFunctorPow.sid_1_2
#print axioms LibFunctorPow.sid_1_3
#print axioms LibFunctorPow.sid_1_4
#print axioms LibFunctorPow.sid_1_5
#print axioms LibFunctorPow.sid_2_0
#print axioms LibFunctorPow.sid_2_1
#print axioms LibFunctorPow.sid_2_2
#print axioms LibFunctorPow.sid_2_3
#print axioms LibFunctorPow.sid_2_4
#print axioms LibFunctorPow.sid_2_5
#print axioms LibFunctorPow.sid_3_0
#print axioms LibFunctorPow.sid_3_1
#print axioms LibFunctorPow.sid_3_2
#print axioms LibFunctorPow.sid_3_3
#print axioms LibFunctorPow.sid_3_4
#print axioms LibFunctorPow.sid_3_5
#print axioms LibFunctorPow.sid_4_0
#print axioms LibFunctorPow.sid_4_1
#print axioms LibFunctorPow.sid_4_2
#print axioms LibFunctorPow.sid_4_3
#print axioms LibFunctorPow.sid_4_4
#print axioms LibFunctorPow.sid_4_5
#print axioms LibFunctorPow.sid_5_0
#print axioms LibFunctorPow.sid_5_1
#print axioms LibFunctorPow.sid_5_2
#print axioms LibFunctorPow.sid_5_3
#print axioms LibFunctorPow.sid_5_4
#print axioms LibFunctorPow.sid_5_5
#print axioms LibFunctorPow.sym2_id

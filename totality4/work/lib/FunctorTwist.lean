/-
  lib/FunctorTwist.lean — T46 shared library, cycle 607 (G335, G336): scalar twists of ∧², ∧³, Sym² (4×4).

  any commutative ring, M any 4×4, c ∈ R:
    ext2_smul / ext3_smul / sym2_smul    ∧²(cM) = c²∧²M, ∧³(cM) = c³∧³M, Sym²(cM) = c²Sym²M   (entrywise)
    ext2_twist / ext3_twist / sym2_twist L(F(cM))(x) = L(FM)(c^k x)                           (TwistLocal)
  Lean 4 core only, no axioms.
-/
import lib.Ext3Sq

namespace LibFunctorTwist
open DetChain LibRing LibSum LibSemi LibMat LibDet LibEulerSum

variable {R : Type} (K : CRing R) (M : Nat → Nat → R) (c : R)

theorem e2_0_0 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 0 0 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 0 0) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 1))) (K.neg (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 1)) (K.neg (K.mul (M 0 1) (M 1 0)))); lib_ring
theorem e2_0_1 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 0 1 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 0 1) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 2))) (K.neg (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 0)))); lib_ring
theorem e2_0_2 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 0 2 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 0 2) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 3)) (K.neg (K.mul (M 0 3) (M 1 0)))); lib_ring
theorem e2_0_3 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 0 3 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 0 3) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 2))) (K.neg (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 1 2)) (K.neg (K.mul (M 0 2) (M 1 1)))); lib_ring
theorem e2_0_4 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 0 4 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 0 4) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 1 3)) (K.neg (K.mul (M 0 3) (M 1 1)))); lib_ring
theorem e2_0_5 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 0 5 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 0 5) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 2))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 1 3)) (K.neg (K.mul (M 0 3) (M 1 2)))); lib_ring
theorem e2_1_0 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 1 0 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 1 0) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 1))) (K.neg (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 1)) (K.neg (K.mul (M 0 1) (M 2 0)))); lib_ring
theorem e2_1_1 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 1 1 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 1 1) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 2))) (K.neg (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 0)))); lib_ring
theorem e2_1_2 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 1 2 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 1 2) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 3)) (K.neg (K.mul (M 0 3) (M 2 0)))); lib_ring
theorem e2_1_3 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 1 3 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 1 3) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 2))) (K.neg (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 2 2)) (K.neg (K.mul (M 0 2) (M 2 1)))); lib_ring
theorem e2_1_4 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 1 4 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 1 4) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 2 3)) (K.neg (K.mul (M 0 3) (M 2 1)))); lib_ring
theorem e2_1_5 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 1 5 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 1 5) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 2))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 2 3)) (K.neg (K.mul (M 0 3) (M 2 2)))); lib_ring
theorem e2_2_0 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 2 0 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 2 0) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 1))) (K.neg (K.mul (K.mul c (M 0 1)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 1)) (K.neg (K.mul (M 0 1) (M 3 0)))); lib_ring
theorem e2_2_1 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 2 1 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 2 1) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 2))) (K.neg (K.mul (K.mul c (M 0 2)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 2)) (K.neg (K.mul (M 0 2) (M 3 0)))); lib_ring
theorem e2_2_2 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 2 2 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 2 2) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 0)))); lib_ring
theorem e2_2_3 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 2 3 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 2 3) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 3 2))) (K.neg (K.mul (K.mul c (M 0 2)) (K.mul c (M 3 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 3 2)) (K.neg (K.mul (M 0 2) (M 3 1)))); lib_ring
theorem e2_2_4 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 2 4 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 2 4) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 3 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 1)))); lib_ring
theorem e2_2_5 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 2 5 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 2 5) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 0 3)) (K.mul c (M 3 2))))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 3 3)) (K.neg (K.mul (M 0 3) (M 3 2)))); lib_ring
theorem e2_3_0 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 3 0 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 3 0) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 1))) (K.neg (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 1)) (K.neg (K.mul (M 1 1) (M 2 0)))); lib_ring
theorem e2_3_1 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 3 1 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 3 1) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 2))) (K.neg (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 0)))); lib_ring
theorem e2_3_2 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 3 2 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 3 2) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 3))) (K.neg (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 3)) (K.neg (K.mul (M 1 3) (M 2 0)))); lib_ring
theorem e2_3_3 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 3 3 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 3 3) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 2))) (K.neg (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 2 2)) (K.neg (K.mul (M 1 2) (M 2 1)))); lib_ring
theorem e2_3_4 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 3 4 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 3 4) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 3))) (K.neg (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 2 3)) (K.neg (K.mul (M 1 3) (M 2 1)))); lib_ring
theorem e2_3_5 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 3 5 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 3 5) := by
  show (K.add (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 3))) (K.neg (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 2))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 2) (M 2 3)) (K.neg (K.mul (M 1 3) (M 2 2)))); lib_ring
theorem e2_4_0 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 4 0 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 4 0) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 1))) (K.neg (K.mul (K.mul c (M 1 1)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 1)) (K.neg (K.mul (M 1 1) (M 3 0)))); lib_ring
theorem e2_4_1 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 4 1 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 4 1) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 2))) (K.neg (K.mul (K.mul c (M 1 2)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 2)) (K.neg (K.mul (M 1 2) (M 3 0)))); lib_ring
theorem e2_4_2 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 4 2 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 4 2) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 1 3)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 0)))); lib_ring
theorem e2_4_3 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 4 3 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 4 3) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 3 2))) (K.neg (K.mul (K.mul c (M 1 2)) (K.mul c (M 3 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 3 2)) (K.neg (K.mul (M 1 2) (M 3 1)))); lib_ring
theorem e2_4_4 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 4 4 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 4 4) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 1 3)) (K.mul c (M 3 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 1)))); lib_ring
theorem e2_4_5 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 4 5 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 4 5) := by
  show (K.add (K.mul (K.mul c (M 1 2)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 1 3)) (K.mul c (M 3 2))))) = K.mul (K.mul c c) (K.add (K.mul (M 1 2) (M 3 3)) (K.neg (K.mul (M 1 3) (M 3 2)))); lib_ring
theorem e2_5_0 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 5 0 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 5 0) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 1))) (K.neg (K.mul (K.mul c (M 2 1)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 1)) (K.neg (K.mul (M 2 1) (M 3 0)))); lib_ring
theorem e2_5_1 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 5 1 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 5 1) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 2))) (K.neg (K.mul (K.mul c (M 2 2)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 2)) (K.neg (K.mul (M 2 2) (M 3 0)))); lib_ring
theorem e2_5_2 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 5 2 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 5 2) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 2 3)) (K.mul c (M 3 0))))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 0)))); lib_ring
theorem e2_5_3 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 5 3 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 5 3) := by
  show (K.add (K.mul (K.mul c (M 2 1)) (K.mul c (M 3 2))) (K.neg (K.mul (K.mul c (M 2 2)) (K.mul c (M 3 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 2 1) (M 3 2)) (K.neg (K.mul (M 2 2) (M 3 1)))); lib_ring
theorem e2_5_4 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 5 4 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 5 4) := by
  show (K.add (K.mul (K.mul c (M 2 1)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 2 3)) (K.mul c (M 3 1))))) = K.mul (K.mul c c) (K.add (K.mul (M 2 1) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 1)))); lib_ring
theorem e2_5_5 : LibExt2Four.ext2 K (fun i j => K.mul c (M i j)) 5 5 = K.mul (K.mul c c) (LibExt2Four.ext2 K M 5 5) := by
  show (K.add (K.mul (K.mul c (M 2 2)) (K.mul c (M 3 3))) (K.neg (K.mul (K.mul c (M 2 3)) (K.mul c (M 3 2))))) = K.mul (K.mul c c) (K.add (K.mul (M 2 2) (M 3 3)) (K.neg (K.mul (M 2 3) (M 3 2)))); lib_ring
theorem e3_0_0 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 0 0 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 0 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 1))) (K.mul c (M 2 2))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 2))) (K.mul c (M 2 0)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 0))) (K.mul c (M 2 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 1))) (K.mul c (M 2 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 2))) (K.mul c (M 2 1)))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 0))) (K.mul c (M 2 2)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 2))))); lib_ring
theorem e3_0_1 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 0 1 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 0 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 1))) (K.mul c (M 2 3))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 3))) (K.mul c (M 2 0)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 0))) (K.mul c (M 2 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 1))) (K.mul c (M 2 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 3))) (K.mul c (M 2 1)))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 0))) (K.mul c (M 2 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 2 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 2 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 2 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 2 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 2 3))))); lib_ring
theorem e3_0_2 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 0 2 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 0 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 2))) (K.mul c (M 2 3))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 3))) (K.mul c (M 2 0)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 0))) (K.mul c (M 2 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 2))) (K.mul c (M 2 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 3))) (K.mul c (M 2 2)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 0))) (K.mul c (M 2 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 2)) (M 2 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 2 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 2 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 2 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 2 2))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 2 3))))); lib_ring
theorem e3_0_3 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 0 3 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 0 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 2))) (K.mul c (M 2 3))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 3))) (K.mul c (M 2 1)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 1))) (K.mul c (M 2 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 2))) (K.mul c (M 2 1))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 3))) (K.mul c (M 2 2)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 1))) (K.mul c (M 2 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 1) (M 1 2)) (M 2 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 2 1))) (K.mul (K.mul (M 0 3) (M 1 1)) (M 2 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 2 1)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 2 2))) (K.mul (K.mul (M 0 2) (M 1 1)) (M 2 3))))); lib_ring
theorem e3_1_0 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 1 0 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 1 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 1))) (K.mul c (M 3 2))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 2))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 0))) (K.mul c (M 3 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 1))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 2))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 0))) (K.mul c (M 3 2)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 2)) (K.mul (K.mul (M 0 1) (M 1 2)) (M 3 0))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 2)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 2))))); lib_ring
theorem e3_1_1 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 1 1 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 1 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 1))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 3))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 0))) (K.mul c (M 3 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 1))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 3))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 0))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 1 0)) (M 3 3))))); lib_ring
theorem e3_1_2 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 1 2 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 1 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 2))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 3))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 0))) (K.mul c (M 3 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 2))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 3))) (K.mul c (M 3 2)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 0))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 1 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 1 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 1 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 1 0)) (M 3 3))))); lib_ring
theorem e3_1_3 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 1 3 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 1 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 2))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 3))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 1))) (K.mul c (M 3 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 2))) (K.mul c (M 3 1))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 3))) (K.mul c (M 3 2)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 1))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 1) (M 1 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 1 3)) (M 3 1))) (K.mul (K.mul (M 0 3) (M 1 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 1 2)) (M 3 1)) (K.mul (K.mul (M 0 1) (M 1 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 1 1)) (M 3 3))))); lib_ring
theorem e3_2_0 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 2 0 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 2 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 1))) (K.mul c (M 3 2))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 2))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 0))) (K.mul c (M 3 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 1))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 2))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 0))) (K.mul c (M 3 2)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 1)) (M 3 2)) (K.mul (K.mul (M 0 1) (M 2 2)) (M 3 0))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 2) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 2 0)) (M 3 2))))); lib_ring
theorem e3_2_1 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 2 1 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 2 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 1))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 3))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 0))) (K.mul c (M 3 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 1))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 3))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 0))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 1)) (M 3 3)) (K.mul (K.mul (M 0 1) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 0 1) (M 2 0)) (M 3 3))))); lib_ring
theorem e3_2_2 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 2 2 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 2 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 2))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 3))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 0))) (K.mul c (M 3 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 2))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 3))) (K.mul c (M 3 2)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 0))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 0 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 0 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 0)) (M 3 3))))); lib_ring
theorem e3_2_3 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 2 3 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 2 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 2))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 3))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 1))) (K.mul c (M 3 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 2))) (K.mul c (M 3 1))) (K.mul (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 3))) (K.mul c (M 3 2)))) (K.mul (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 1))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 0 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 0 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 0 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 0 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 0 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 0 2) (M 2 1)) (M 3 3))))); lib_ring
theorem e3_3_0 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 3 0 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 3 0) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 1))) (K.mul c (M 3 2))) (K.mul (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 2))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 0))) (K.mul c (M 3 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 1))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 2))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 0))) (K.mul c (M 3 2)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 1 0) (M 2 1)) (M 3 2)) (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 0))) (K.mul (K.mul (M 1 2) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 1 0) (M 2 2)) (M 3 1))) (K.mul (K.mul (M 1 1) (M 2 0)) (M 3 2))))); lib_ring
theorem e3_3_1 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 3 1 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 3 1) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 1))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 3))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 0))) (K.mul c (M 3 1)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 1))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 3))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 0))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 1 0) (M 2 1)) (M 3 3)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 1 3) (M 2 0)) (M 3 1))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 0)) (K.mul (K.mul (M 1 0) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 1) (M 2 0)) (M 3 3))))); lib_ring
theorem e3_3_2 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 3 2 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 3 2) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 2))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 3))) (K.mul c (M 3 0)))) (K.mul (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 0))) (K.mul c (M 3 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 2))) (K.mul c (M 3 0))) (K.mul (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 3))) (K.mul c (M 3 2)))) (K.mul (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 0))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 1 0) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 0))) (K.mul (K.mul (M 1 3) (M 2 0)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 0)) (K.mul (K.mul (M 1 0) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 0)) (M 3 3))))); lib_ring
theorem e3_3_3 : LibExt3Four.ext3 K (fun i j => K.mul c (M i j)) 3 3 = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M 3 3) := by
  show (K.add (K.add (K.add (K.mul (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 2))) (K.mul c (M 3 3))) (K.mul (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 3))) (K.mul c (M 3 1)))) (K.mul (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 1))) (K.mul c (M 3 2)))) (K.neg (K.add (K.add (K.mul (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 2))) (K.mul c (M 3 1))) (K.mul (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 3))) (K.mul c (M 3 2)))) (K.mul (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 1))) (K.mul c (M 3 3)))))) = K.mul (K.mul (K.mul c c) c) (K.add (K.add (K.add (K.mul (K.mul (M 1 1) (M 2 2)) (M 3 3)) (K.mul (K.mul (M 1 2) (M 2 3)) (M 3 1))) (K.mul (K.mul (M 1 3) (M 2 1)) (M 3 2))) (K.neg (K.add (K.add (K.mul (K.mul (M 1 3) (M 2 2)) (M 3 1)) (K.mul (K.mul (M 1 1) (M 2 3)) (M 3 2))) (K.mul (K.mul (M 1 2) (M 2 1)) (M 3 3))))); lib_ring
theorem s2_0_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 0) := by
  show (K.mul (K.mul c (M 0 0)) (K.mul c (M 0 0))) = K.mul (K.mul c c) (K.mul (M 0 0) (M 0 0)); lib_ring
theorem s2_0_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 1) := by
  show (K.mul (K.mul c (M 0 0)) (K.mul c (M 0 1))) = K.mul (K.mul c c) (K.mul (M 0 0) (M 0 1)); lib_ring
theorem s2_0_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 2) := by
  show (K.mul (K.mul c (M 0 0)) (K.mul c (M 0 2))) = K.mul (K.mul c c) (K.mul (M 0 0) (M 0 2)); lib_ring
theorem s2_0_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 3) := by
  show (K.mul (K.mul c (M 0 0)) (K.mul c (M 0 3))) = K.mul (K.mul c c) (K.mul (M 0 0) (M 0 3)); lib_ring
theorem s2_0_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 4) := by
  show (K.mul (K.mul c (M 0 1)) (K.mul c (M 0 1))) = K.mul (K.mul c c) (K.mul (M 0 1) (M 0 1)); lib_ring
theorem s2_0_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 5) := by
  show (K.mul (K.mul c (M 0 1)) (K.mul c (M 0 2))) = K.mul (K.mul c c) (K.mul (M 0 1) (M 0 2)); lib_ring
theorem s2_0_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 6) := by
  show (K.mul (K.mul c (M 0 1)) (K.mul c (M 0 3))) = K.mul (K.mul c c) (K.mul (M 0 1) (M 0 3)); lib_ring
theorem s2_0_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 7) := by
  show (K.mul (K.mul c (M 0 2)) (K.mul c (M 0 2))) = K.mul (K.mul c c) (K.mul (M 0 2) (M 0 2)); lib_ring
theorem s2_0_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 8) := by
  show (K.mul (K.mul c (M 0 2)) (K.mul c (M 0 3))) = K.mul (K.mul c c) (K.mul (M 0 2) (M 0 3)); lib_ring
theorem s2_0_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 0 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 0 9) := by
  show (K.mul (K.mul c (M 0 3)) (K.mul c (M 0 3))) = K.mul (K.mul c c) (K.mul (M 0 3) (M 0 3)); lib_ring
theorem s2_1_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 0) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 0))) (K.mul (K.mul c (M 1 0)) (K.mul c (M 0 0)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 0)) (K.mul (M 1 0) (M 0 0))); lib_ring
theorem s2_1_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 1) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 1))) (K.mul (K.mul c (M 1 0)) (K.mul c (M 0 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 1)) (K.mul (M 1 0) (M 0 1))); lib_ring
theorem s2_1_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 2) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 2))) (K.mul (K.mul c (M 1 0)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 2)) (K.mul (M 1 0) (M 0 2))); lib_ring
theorem s2_1_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 3) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 1 3))) (K.mul (K.mul c (M 1 0)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 1 3)) (K.mul (M 1 0) (M 0 3))); lib_ring
theorem s2_1_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 4) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 1))) (K.mul (K.mul c (M 1 1)) (K.mul c (M 0 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 1 1)) (K.mul (M 1 1) (M 0 1))); lib_ring
theorem s2_1_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 5) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 2))) (K.mul (K.mul c (M 1 1)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 1 2)) (K.mul (M 1 1) (M 0 2))); lib_ring
theorem s2_1_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 6) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 1 3))) (K.mul (K.mul c (M 1 1)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 1 3)) (K.mul (M 1 1) (M 0 3))); lib_ring
theorem s2_1_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 7) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 2))) (K.mul (K.mul c (M 1 2)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 1 2)) (K.mul (M 1 2) (M 0 2))); lib_ring
theorem s2_1_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 8) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 1 3))) (K.mul (K.mul c (M 1 2)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 1 3)) (K.mul (M 1 2) (M 0 3))); lib_ring
theorem s2_1_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 1 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 1 9) := by
  show (K.add (K.mul (K.mul c (M 0 3)) (K.mul c (M 1 3))) (K.mul (K.mul c (M 1 3)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 3) (M 1 3)) (K.mul (M 1 3) (M 0 3))); lib_ring
theorem s2_2_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 0) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 0))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 0 0)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 0)) (K.mul (M 2 0) (M 0 0))); lib_ring
theorem s2_2_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 1) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 1))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 0 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 1)) (K.mul (M 2 0) (M 0 1))); lib_ring
theorem s2_2_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 2) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 2))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 2)) (K.mul (M 2 0) (M 0 2))); lib_ring
theorem s2_2_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 3) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 2 3)) (K.mul (M 2 0) (M 0 3))); lib_ring
theorem s2_2_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 4) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 1))) (K.mul (K.mul c (M 2 1)) (K.mul c (M 0 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 2 1)) (K.mul (M 2 1) (M 0 1))); lib_ring
theorem s2_2_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 5) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 2))) (K.mul (K.mul c (M 2 1)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 2 2)) (K.mul (M 2 1) (M 0 2))); lib_ring
theorem s2_2_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 6) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 1)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 2 3)) (K.mul (M 2 1) (M 0 3))); lib_ring
theorem s2_2_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 7) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 2))) (K.mul (K.mul c (M 2 2)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 2 2)) (K.mul (M 2 2) (M 0 2))); lib_ring
theorem s2_2_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 8) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 2)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 2 3)) (K.mul (M 2 2) (M 0 3))); lib_ring
theorem s2_2_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 2 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 2 9) := by
  show (K.add (K.mul (K.mul c (M 0 3)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 3)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 3) (M 2 3)) (K.mul (M 2 3) (M 0 3))); lib_ring
theorem s2_3_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 0) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 0))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 0 0)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 0)) (K.mul (M 3 0) (M 0 0))); lib_ring
theorem s2_3_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 1) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 1))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 0 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 1)) (K.mul (M 3 0) (M 0 1))); lib_ring
theorem s2_3_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 2) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 2)) (K.mul (M 3 0) (M 0 2))); lib_ring
theorem s2_3_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 3) := by
  show (K.add (K.mul (K.mul c (M 0 0)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 0) (M 3 3)) (K.mul (M 3 0) (M 0 3))); lib_ring
theorem s2_3_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 4) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 3 1))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 0 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 3 1)) (K.mul (M 3 1) (M 0 1))); lib_ring
theorem s2_3_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 5) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 3 2)) (K.mul (M 3 1) (M 0 2))); lib_ring
theorem s2_3_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 6) := by
  show (K.add (K.mul (K.mul c (M 0 1)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 1) (M 3 3)) (K.mul (M 3 1) (M 0 3))); lib_ring
theorem s2_3_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 7) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 2)) (K.mul c (M 0 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 3 2)) (K.mul (M 3 2) (M 0 2))); lib_ring
theorem s2_3_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 8) := by
  show (K.add (K.mul (K.mul c (M 0 2)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 2)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 2) (M 3 3)) (K.mul (M 3 2) (M 0 3))); lib_ring
theorem s2_3_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 3 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 3 9) := by
  show (K.add (K.mul (K.mul c (M 0 3)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 3)) (K.mul c (M 0 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 0 3) (M 3 3)) (K.mul (M 3 3) (M 0 3))); lib_ring
theorem s2_4_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 0) := by
  show (K.mul (K.mul c (M 1 0)) (K.mul c (M 1 0))) = K.mul (K.mul c c) (K.mul (M 1 0) (M 1 0)); lib_ring
theorem s2_4_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 1) := by
  show (K.mul (K.mul c (M 1 0)) (K.mul c (M 1 1))) = K.mul (K.mul c c) (K.mul (M 1 0) (M 1 1)); lib_ring
theorem s2_4_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 2) := by
  show (K.mul (K.mul c (M 1 0)) (K.mul c (M 1 2))) = K.mul (K.mul c c) (K.mul (M 1 0) (M 1 2)); lib_ring
theorem s2_4_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 3) := by
  show (K.mul (K.mul c (M 1 0)) (K.mul c (M 1 3))) = K.mul (K.mul c c) (K.mul (M 1 0) (M 1 3)); lib_ring
theorem s2_4_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 4) := by
  show (K.mul (K.mul c (M 1 1)) (K.mul c (M 1 1))) = K.mul (K.mul c c) (K.mul (M 1 1) (M 1 1)); lib_ring
theorem s2_4_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 5) := by
  show (K.mul (K.mul c (M 1 1)) (K.mul c (M 1 2))) = K.mul (K.mul c c) (K.mul (M 1 1) (M 1 2)); lib_ring
theorem s2_4_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 6) := by
  show (K.mul (K.mul c (M 1 1)) (K.mul c (M 1 3))) = K.mul (K.mul c c) (K.mul (M 1 1) (M 1 3)); lib_ring
theorem s2_4_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 7) := by
  show (K.mul (K.mul c (M 1 2)) (K.mul c (M 1 2))) = K.mul (K.mul c c) (K.mul (M 1 2) (M 1 2)); lib_ring
theorem s2_4_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 8) := by
  show (K.mul (K.mul c (M 1 2)) (K.mul c (M 1 3))) = K.mul (K.mul c c) (K.mul (M 1 2) (M 1 3)); lib_ring
theorem s2_4_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 4 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 4 9) := by
  show (K.mul (K.mul c (M 1 3)) (K.mul c (M 1 3))) = K.mul (K.mul c c) (K.mul (M 1 3) (M 1 3)); lib_ring
theorem s2_5_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 0) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 0))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 1 0)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 0)) (K.mul (M 2 0) (M 1 0))); lib_ring
theorem s2_5_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 1) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 1))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 1 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 1)) (K.mul (M 2 0) (M 1 1))); lib_ring
theorem s2_5_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 2) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 2))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 1 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 2)) (K.mul (M 2 0) (M 1 2))); lib_ring
theorem s2_5_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 3) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 0)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 2 3)) (K.mul (M 2 0) (M 1 3))); lib_ring
theorem s2_5_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 4) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 1))) (K.mul (K.mul c (M 2 1)) (K.mul c (M 1 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 2 1)) (K.mul (M 2 1) (M 1 1))); lib_ring
theorem s2_5_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 5) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 2))) (K.mul (K.mul c (M 2 1)) (K.mul c (M 1 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 2 2)) (K.mul (M 2 1) (M 1 2))); lib_ring
theorem s2_5_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 6) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 1)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 2 3)) (K.mul (M 2 1) (M 1 3))); lib_ring
theorem s2_5_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 7) := by
  show (K.add (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 2))) (K.mul (K.mul c (M 2 2)) (K.mul c (M 1 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 2) (M 2 2)) (K.mul (M 2 2) (M 1 2))); lib_ring
theorem s2_5_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 8) := by
  show (K.add (K.mul (K.mul c (M 1 2)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 2)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 2) (M 2 3)) (K.mul (M 2 2) (M 1 3))); lib_ring
theorem s2_5_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 5 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 5 9) := by
  show (K.add (K.mul (K.mul c (M 1 3)) (K.mul c (M 2 3))) (K.mul (K.mul c (M 2 3)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 3) (M 2 3)) (K.mul (M 2 3) (M 1 3))); lib_ring
theorem s2_6_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 0) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 0))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 1 0)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 0)) (K.mul (M 3 0) (M 1 0))); lib_ring
theorem s2_6_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 1) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 1))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 1 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 1)) (K.mul (M 3 0) (M 1 1))); lib_ring
theorem s2_6_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 2) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 1 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 2)) (K.mul (M 3 0) (M 1 2))); lib_ring
theorem s2_6_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 3) := by
  show (K.add (K.mul (K.mul c (M 1 0)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 0) (M 3 3)) (K.mul (M 3 0) (M 1 3))); lib_ring
theorem s2_6_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 4) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 3 1))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 1 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 3 1)) (K.mul (M 3 1) (M 1 1))); lib_ring
theorem s2_6_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 5) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 1 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 3 2)) (K.mul (M 3 1) (M 1 2))); lib_ring
theorem s2_6_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 6) := by
  show (K.add (K.mul (K.mul c (M 1 1)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 1) (M 3 3)) (K.mul (M 3 1) (M 1 3))); lib_ring
theorem s2_6_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 7) := by
  show (K.add (K.mul (K.mul c (M 1 2)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 2)) (K.mul c (M 1 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 2) (M 3 2)) (K.mul (M 3 2) (M 1 2))); lib_ring
theorem s2_6_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 8) := by
  show (K.add (K.mul (K.mul c (M 1 2)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 2)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 2) (M 3 3)) (K.mul (M 3 2) (M 1 3))); lib_ring
theorem s2_6_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 6 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 6 9) := by
  show (K.add (K.mul (K.mul c (M 1 3)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 3)) (K.mul c (M 1 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 1 3) (M 3 3)) (K.mul (M 3 3) (M 1 3))); lib_ring
theorem s2_7_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 0) := by
  show (K.mul (K.mul c (M 2 0)) (K.mul c (M 2 0))) = K.mul (K.mul c c) (K.mul (M 2 0) (M 2 0)); lib_ring
theorem s2_7_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 1) := by
  show (K.mul (K.mul c (M 2 0)) (K.mul c (M 2 1))) = K.mul (K.mul c c) (K.mul (M 2 0) (M 2 1)); lib_ring
theorem s2_7_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 2) := by
  show (K.mul (K.mul c (M 2 0)) (K.mul c (M 2 2))) = K.mul (K.mul c c) (K.mul (M 2 0) (M 2 2)); lib_ring
theorem s2_7_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 3) := by
  show (K.mul (K.mul c (M 2 0)) (K.mul c (M 2 3))) = K.mul (K.mul c c) (K.mul (M 2 0) (M 2 3)); lib_ring
theorem s2_7_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 4) := by
  show (K.mul (K.mul c (M 2 1)) (K.mul c (M 2 1))) = K.mul (K.mul c c) (K.mul (M 2 1) (M 2 1)); lib_ring
theorem s2_7_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 5) := by
  show (K.mul (K.mul c (M 2 1)) (K.mul c (M 2 2))) = K.mul (K.mul c c) (K.mul (M 2 1) (M 2 2)); lib_ring
theorem s2_7_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 6) := by
  show (K.mul (K.mul c (M 2 1)) (K.mul c (M 2 3))) = K.mul (K.mul c c) (K.mul (M 2 1) (M 2 3)); lib_ring
theorem s2_7_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 7) := by
  show (K.mul (K.mul c (M 2 2)) (K.mul c (M 2 2))) = K.mul (K.mul c c) (K.mul (M 2 2) (M 2 2)); lib_ring
theorem s2_7_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 8) := by
  show (K.mul (K.mul c (M 2 2)) (K.mul c (M 2 3))) = K.mul (K.mul c c) (K.mul (M 2 2) (M 2 3)); lib_ring
theorem s2_7_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 7 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 7 9) := by
  show (K.mul (K.mul c (M 2 3)) (K.mul c (M 2 3))) = K.mul (K.mul c c) (K.mul (M 2 3) (M 2 3)); lib_ring
theorem s2_8_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 0) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 0))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 2 0)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 0)) (K.mul (M 3 0) (M 2 0))); lib_ring
theorem s2_8_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 1) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 1))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 2 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 1)) (K.mul (M 3 0) (M 2 1))); lib_ring
theorem s2_8_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 2) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 2 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 2)) (K.mul (M 3 0) (M 2 2))); lib_ring
theorem s2_8_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 3) := by
  show (K.add (K.mul (K.mul c (M 2 0)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 0)) (K.mul c (M 2 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 0) (M 3 3)) (K.mul (M 3 0) (M 2 3))); lib_ring
theorem s2_8_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 4) := by
  show (K.add (K.mul (K.mul c (M 2 1)) (K.mul c (M 3 1))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 2 1)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 1) (M 3 1)) (K.mul (M 3 1) (M 2 1))); lib_ring
theorem s2_8_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 5) := by
  show (K.add (K.mul (K.mul c (M 2 1)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 2 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 1) (M 3 2)) (K.mul (M 3 1) (M 2 2))); lib_ring
theorem s2_8_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 6) := by
  show (K.add (K.mul (K.mul c (M 2 1)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 1)) (K.mul c (M 2 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 1) (M 3 3)) (K.mul (M 3 1) (M 2 3))); lib_ring
theorem s2_8_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 7) := by
  show (K.add (K.mul (K.mul c (M 2 2)) (K.mul c (M 3 2))) (K.mul (K.mul c (M 3 2)) (K.mul c (M 2 2)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 2) (M 3 2)) (K.mul (M 3 2) (M 2 2))); lib_ring
theorem s2_8_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 8) := by
  show (K.add (K.mul (K.mul c (M 2 2)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 2)) (K.mul c (M 2 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 2) (M 3 3)) (K.mul (M 3 2) (M 2 3))); lib_ring
theorem s2_8_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 8 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 8 9) := by
  show (K.add (K.mul (K.mul c (M 2 3)) (K.mul c (M 3 3))) (K.mul (K.mul c (M 3 3)) (K.mul c (M 2 3)))) = K.mul (K.mul c c) (K.add (K.mul (M 2 3) (M 3 3)) (K.mul (M 3 3) (M 2 3))); lib_ring
theorem s2_9_0 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 0 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 0) := by
  show (K.mul (K.mul c (M 3 0)) (K.mul c (M 3 0))) = K.mul (K.mul c c) (K.mul (M 3 0) (M 3 0)); lib_ring
theorem s2_9_1 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 1 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 1) := by
  show (K.mul (K.mul c (M 3 0)) (K.mul c (M 3 1))) = K.mul (K.mul c c) (K.mul (M 3 0) (M 3 1)); lib_ring
theorem s2_9_2 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 2 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 2) := by
  show (K.mul (K.mul c (M 3 0)) (K.mul c (M 3 2))) = K.mul (K.mul c c) (K.mul (M 3 0) (M 3 2)); lib_ring
theorem s2_9_3 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 3 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 3) := by
  show (K.mul (K.mul c (M 3 0)) (K.mul c (M 3 3))) = K.mul (K.mul c c) (K.mul (M 3 0) (M 3 3)); lib_ring
theorem s2_9_4 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 4 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 4) := by
  show (K.mul (K.mul c (M 3 1)) (K.mul c (M 3 1))) = K.mul (K.mul c c) (K.mul (M 3 1) (M 3 1)); lib_ring
theorem s2_9_5 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 5 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 5) := by
  show (K.mul (K.mul c (M 3 1)) (K.mul c (M 3 2))) = K.mul (K.mul c c) (K.mul (M 3 1) (M 3 2)); lib_ring
theorem s2_9_6 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 6 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 6) := by
  show (K.mul (K.mul c (M 3 1)) (K.mul c (M 3 3))) = K.mul (K.mul c c) (K.mul (M 3 1) (M 3 3)); lib_ring
theorem s2_9_7 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 7 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 7) := by
  show (K.mul (K.mul c (M 3 2)) (K.mul c (M 3 2))) = K.mul (K.mul c c) (K.mul (M 3 2) (M 3 2)); lib_ring
theorem s2_9_8 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 8 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 8) := by
  show (K.mul (K.mul c (M 3 2)) (K.mul c (M 3 3))) = K.mul (K.mul c c) (K.mul (M 3 2) (M 3 3)); lib_ring
theorem s2_9_9 : LibSym2Four.sym2 K (fun i j => K.mul c (M i j)) 9 9 = K.mul (K.mul c c) (LibSym2Four.sym2 K M 9 9) := by
  show (K.mul (K.mul c (M 3 3)) (K.mul c (M 3 3))) = K.mul (K.mul c c) (K.mul (M 3 3) (M 3 3)); lib_ring

theorem ext2_smul (i j : Nat) (hi : i < 6) (hj : j < 6) : LibExt2Four.ext2 K (fun a b => K.mul c (M a b)) i j = K.mul (K.mul c c) (LibExt2Four.ext2 K M i j) := by
  rcases LibCGGen2.six i hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibCGGen2.six j hj with rfl | rfl | rfl | rfl | rfl | rfl
  · exact e2_0_0 K M c
  · exact e2_0_1 K M c
  · exact e2_0_2 K M c
  · exact e2_0_3 K M c
  · exact e2_0_4 K M c
  · exact e2_0_5 K M c
  · exact e2_1_0 K M c
  · exact e2_1_1 K M c
  · exact e2_1_2 K M c
  · exact e2_1_3 K M c
  · exact e2_1_4 K M c
  · exact e2_1_5 K M c
  · exact e2_2_0 K M c
  · exact e2_2_1 K M c
  · exact e2_2_2 K M c
  · exact e2_2_3 K M c
  · exact e2_2_4 K M c
  · exact e2_2_5 K M c
  · exact e2_3_0 K M c
  · exact e2_3_1 K M c
  · exact e2_3_2 K M c
  · exact e2_3_3 K M c
  · exact e2_3_4 K M c
  · exact e2_3_5 K M c
  · exact e2_4_0 K M c
  · exact e2_4_1 K M c
  · exact e2_4_2 K M c
  · exact e2_4_3 K M c
  · exact e2_4_4 K M c
  · exact e2_4_5 K M c
  · exact e2_5_0 K M c
  · exact e2_5_1 K M c
  · exact e2_5_2 K M c
  · exact e2_5_3 K M c
  · exact e2_5_4 K M c
  · exact e2_5_5 K M c

theorem ext3_smul (i j : Nat) (hi : i < 4) (hj : j < 4) : LibExt3Four.ext3 K (fun a b => K.mul c (M a b)) i j = K.mul (K.mul (K.mul c c) c) (LibExt3Four.ext3 K M i j) := by
  rcases LibSym3Tri.four i hi with rfl | rfl | rfl | rfl <;> rcases LibSym3Tri.four j hj with rfl | rfl | rfl | rfl
  · exact e3_0_0 K M c
  · exact e3_0_1 K M c
  · exact e3_0_2 K M c
  · exact e3_0_3 K M c
  · exact e3_1_0 K M c
  · exact e3_1_1 K M c
  · exact e3_1_2 K M c
  · exact e3_1_3 K M c
  · exact e3_2_0 K M c
  · exact e3_2_1 K M c
  · exact e3_2_2 K M c
  · exact e3_2_3 K M c
  · exact e3_3_0 K M c
  · exact e3_3_1 K M c
  · exact e3_3_2 K M c
  · exact e3_3_3 K M c

theorem sym2_smul (i j : Nat) (hi : i < 10) (hj : j < 10) : LibSym2Four.sym2 K (fun a b => K.mul c (M a b)) i j = K.mul (K.mul c c) (LibSym2Four.sym2 K M i j) := by
  rcases LibSym2Four.ten i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rcases LibSym2Four.ten j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s2_0_0 K M c
  · exact s2_0_1 K M c
  · exact s2_0_2 K M c
  · exact s2_0_3 K M c
  · exact s2_0_4 K M c
  · exact s2_0_5 K M c
  · exact s2_0_6 K M c
  · exact s2_0_7 K M c
  · exact s2_0_8 K M c
  · exact s2_0_9 K M c
  · exact s2_1_0 K M c
  · exact s2_1_1 K M c
  · exact s2_1_2 K M c
  · exact s2_1_3 K M c
  · exact s2_1_4 K M c
  · exact s2_1_5 K M c
  · exact s2_1_6 K M c
  · exact s2_1_7 K M c
  · exact s2_1_8 K M c
  · exact s2_1_9 K M c
  · exact s2_2_0 K M c
  · exact s2_2_1 K M c
  · exact s2_2_2 K M c
  · exact s2_2_3 K M c
  · exact s2_2_4 K M c
  · exact s2_2_5 K M c
  · exact s2_2_6 K M c
  · exact s2_2_7 K M c
  · exact s2_2_8 K M c
  · exact s2_2_9 K M c
  · exact s2_3_0 K M c
  · exact s2_3_1 K M c
  · exact s2_3_2 K M c
  · exact s2_3_3 K M c
  · exact s2_3_4 K M c
  · exact s2_3_5 K M c
  · exact s2_3_6 K M c
  · exact s2_3_7 K M c
  · exact s2_3_8 K M c
  · exact s2_3_9 K M c
  · exact s2_4_0 K M c
  · exact s2_4_1 K M c
  · exact s2_4_2 K M c
  · exact s2_4_3 K M c
  · exact s2_4_4 K M c
  · exact s2_4_5 K M c
  · exact s2_4_6 K M c
  · exact s2_4_7 K M c
  · exact s2_4_8 K M c
  · exact s2_4_9 K M c
  · exact s2_5_0 K M c
  · exact s2_5_1 K M c
  · exact s2_5_2 K M c
  · exact s2_5_3 K M c
  · exact s2_5_4 K M c
  · exact s2_5_5 K M c
  · exact s2_5_6 K M c
  · exact s2_5_7 K M c
  · exact s2_5_8 K M c
  · exact s2_5_9 K M c
  · exact s2_6_0 K M c
  · exact s2_6_1 K M c
  · exact s2_6_2 K M c
  · exact s2_6_3 K M c
  · exact s2_6_4 K M c
  · exact s2_6_5 K M c
  · exact s2_6_6 K M c
  · exact s2_6_7 K M c
  · exact s2_6_8 K M c
  · exact s2_6_9 K M c
  · exact s2_7_0 K M c
  · exact s2_7_1 K M c
  · exact s2_7_2 K M c
  · exact s2_7_3 K M c
  · exact s2_7_4 K M c
  · exact s2_7_5 K M c
  · exact s2_7_6 K M c
  · exact s2_7_7 K M c
  · exact s2_7_8 K M c
  · exact s2_7_9 K M c
  · exact s2_8_0 K M c
  · exact s2_8_1 K M c
  · exact s2_8_2 K M c
  · exact s2_8_3 K M c
  · exact s2_8_4 K M c
  · exact s2_8_5 K M c
  · exact s2_8_6 K M c
  · exact s2_8_7 K M c
  · exact s2_8_8 K M c
  · exact s2_8_9 K M c
  · exact s2_9_0 K M c
  · exact s2_9_1 K M c
  · exact s2_9_2 K M c
  · exact s2_9_3 K M c
  · exact s2_9_4 K M c
  · exact s2_9_5 K M c
  · exact s2_9_6 K M c
  · exact s2_9_7 K M c
  · exact s2_9_8 K M c
  · exact s2_9_9 K M c

theorem twist_gen (n : Nat) (X Y : Nat → Nat → R) (e : R) (h : ∀ i j, i < n → j < n → X i j = K.mul e (Y i j)) (x : R) :
    det K n (imx K X x) = det K n (imx K Y (K.mul e x)) := by
  refine Eq.trans ?_ (LibTwistLocal.twist_euler K e n Y x)
  exact det_ext K n _ _ (fun i j hi hj => by
    show K.add (idM K i j) (K.neg (K.mul x (X i j))) = K.add (idM K i j) (K.neg (K.mul x (K.mul e (Y i j))))
    rw [h i j hi hj])

theorem ext2_twist (x : R) : det K 6 (imx K (LibExt2Four.ext2 K (fun a b => K.mul c (M a b))) x) = det K 6 (imx K (LibExt2Four.ext2 K M) (K.mul (K.mul c c) x)) :=
  twist_gen K 6 _ _ _ (ext2_smul K M c) x
theorem ext3_twist (x : R) : det K 4 (imx K (LibExt3Four.ext3 K (fun a b => K.mul c (M a b))) x) = det K 4 (imx K (LibExt3Four.ext3 K M) (K.mul (K.mul (K.mul c c) c) x)) :=
  twist_gen K 4 _ _ _ (ext3_smul K M c) x
theorem sym2_twist (x : R) : det K 10 (imx K (LibSym2Four.sym2 K (fun a b => K.mul c (M a b))) x) = det K 10 (imx K (LibSym2Four.sym2 K M) (K.mul (K.mul c c) x)) :=
  twist_gen K 10 _ _ _ (sym2_smul K M c) x

end LibFunctorTwist

#print axioms LibFunctorTwist.ext2_twist
#print axioms LibFunctorTwist.ext3_twist
#print axioms LibFunctorTwist.sym2_twist

#print axioms LibFunctorTwist.e2_0_0
#print axioms LibFunctorTwist.e2_0_1
#print axioms LibFunctorTwist.e2_0_2
#print axioms LibFunctorTwist.e2_0_3
#print axioms LibFunctorTwist.e2_0_4
#print axioms LibFunctorTwist.e2_0_5
#print axioms LibFunctorTwist.e2_1_0
#print axioms LibFunctorTwist.e2_1_1
#print axioms LibFunctorTwist.e2_1_2
#print axioms LibFunctorTwist.e2_1_3
#print axioms LibFunctorTwist.e2_1_4
#print axioms LibFunctorTwist.e2_1_5
#print axioms LibFunctorTwist.e2_2_0
#print axioms LibFunctorTwist.e2_2_1
#print axioms LibFunctorTwist.e2_2_2
#print axioms LibFunctorTwist.e2_2_3
#print axioms LibFunctorTwist.e2_2_4
#print axioms LibFunctorTwist.e2_2_5
#print axioms LibFunctorTwist.e2_3_0
#print axioms LibFunctorTwist.e2_3_1
#print axioms LibFunctorTwist.e2_3_2
#print axioms LibFunctorTwist.e2_3_3
#print axioms LibFunctorTwist.e2_3_4
#print axioms LibFunctorTwist.e2_3_5
#print axioms LibFunctorTwist.e2_4_0
#print axioms LibFunctorTwist.e2_4_1
#print axioms LibFunctorTwist.e2_4_2
#print axioms LibFunctorTwist.e2_4_3
#print axioms LibFunctorTwist.e2_4_4
#print axioms LibFunctorTwist.e2_4_5
#print axioms LibFunctorTwist.e2_5_0
#print axioms LibFunctorTwist.e2_5_1
#print axioms LibFunctorTwist.e2_5_2
#print axioms LibFunctorTwist.e2_5_3
#print axioms LibFunctorTwist.e2_5_4
#print axioms LibFunctorTwist.e2_5_5
#print axioms LibFunctorTwist.e3_0_0
#print axioms LibFunctorTwist.e3_0_1
#print axioms LibFunctorTwist.e3_0_2
#print axioms LibFunctorTwist.e3_0_3
#print axioms LibFunctorTwist.e3_1_0
#print axioms LibFunctorTwist.e3_1_1
#print axioms LibFunctorTwist.e3_1_2
#print axioms LibFunctorTwist.e3_1_3
#print axioms LibFunctorTwist.e3_2_0
#print axioms LibFunctorTwist.e3_2_1
#print axioms LibFunctorTwist.e3_2_2
#print axioms LibFunctorTwist.e3_2_3
#print axioms LibFunctorTwist.e3_3_0
#print axioms LibFunctorTwist.e3_3_1
#print axioms LibFunctorTwist.e3_3_2
#print axioms LibFunctorTwist.e3_3_3
#print axioms LibFunctorTwist.s2_0_0
#print axioms LibFunctorTwist.s2_0_1
#print axioms LibFunctorTwist.s2_0_2
#print axioms LibFunctorTwist.s2_0_3
#print axioms LibFunctorTwist.s2_0_4
#print axioms LibFunctorTwist.s2_0_5
#print axioms LibFunctorTwist.s2_0_6
#print axioms LibFunctorTwist.s2_0_7
#print axioms LibFunctorTwist.s2_0_8
#print axioms LibFunctorTwist.s2_0_9
#print axioms LibFunctorTwist.s2_1_0
#print axioms LibFunctorTwist.s2_1_1
#print axioms LibFunctorTwist.s2_1_2
#print axioms LibFunctorTwist.s2_1_3
#print axioms LibFunctorTwist.s2_1_4
#print axioms LibFunctorTwist.s2_1_5
#print axioms LibFunctorTwist.s2_1_6
#print axioms LibFunctorTwist.s2_1_7
#print axioms LibFunctorTwist.s2_1_8
#print axioms LibFunctorTwist.s2_1_9
#print axioms LibFunctorTwist.s2_2_0
#print axioms LibFunctorTwist.s2_2_1
#print axioms LibFunctorTwist.s2_2_2
#print axioms LibFunctorTwist.s2_2_3
#print axioms LibFunctorTwist.s2_2_4
#print axioms LibFunctorTwist.s2_2_5
#print axioms LibFunctorTwist.s2_2_6
#print axioms LibFunctorTwist.s2_2_7
#print axioms LibFunctorTwist.s2_2_8
#print axioms LibFunctorTwist.s2_2_9
#print axioms LibFunctorTwist.s2_3_0
#print axioms LibFunctorTwist.s2_3_1
#print axioms LibFunctorTwist.s2_3_2
#print axioms LibFunctorTwist.s2_3_3
#print axioms LibFunctorTwist.s2_3_4
#print axioms LibFunctorTwist.s2_3_5
#print axioms LibFunctorTwist.s2_3_6
#print axioms LibFunctorTwist.s2_3_7
#print axioms LibFunctorTwist.s2_3_8
#print axioms LibFunctorTwist.s2_3_9
#print axioms LibFunctorTwist.s2_4_0
#print axioms LibFunctorTwist.s2_4_1
#print axioms LibFunctorTwist.s2_4_2
#print axioms LibFunctorTwist.s2_4_3
#print axioms LibFunctorTwist.s2_4_4
#print axioms LibFunctorTwist.s2_4_5
#print axioms LibFunctorTwist.s2_4_6
#print axioms LibFunctorTwist.s2_4_7
#print axioms LibFunctorTwist.s2_4_8
#print axioms LibFunctorTwist.s2_4_9
#print axioms LibFunctorTwist.s2_5_0
#print axioms LibFunctorTwist.s2_5_1
#print axioms LibFunctorTwist.s2_5_2
#print axioms LibFunctorTwist.s2_5_3
#print axioms LibFunctorTwist.s2_5_4
#print axioms LibFunctorTwist.s2_5_5
#print axioms LibFunctorTwist.s2_5_6
#print axioms LibFunctorTwist.s2_5_7
#print axioms LibFunctorTwist.s2_5_8
#print axioms LibFunctorTwist.s2_5_9
#print axioms LibFunctorTwist.s2_6_0
#print axioms LibFunctorTwist.s2_6_1
#print axioms LibFunctorTwist.s2_6_2
#print axioms LibFunctorTwist.s2_6_3
#print axioms LibFunctorTwist.s2_6_4
#print axioms LibFunctorTwist.s2_6_5
#print axioms LibFunctorTwist.s2_6_6
#print axioms LibFunctorTwist.s2_6_7
#print axioms LibFunctorTwist.s2_6_8
#print axioms LibFunctorTwist.s2_6_9
#print axioms LibFunctorTwist.s2_7_0
#print axioms LibFunctorTwist.s2_7_1
#print axioms LibFunctorTwist.s2_7_2
#print axioms LibFunctorTwist.s2_7_3
#print axioms LibFunctorTwist.s2_7_4
#print axioms LibFunctorTwist.s2_7_5
#print axioms LibFunctorTwist.s2_7_6
#print axioms LibFunctorTwist.s2_7_7
#print axioms LibFunctorTwist.s2_7_8
#print axioms LibFunctorTwist.s2_7_9
#print axioms LibFunctorTwist.s2_8_0
#print axioms LibFunctorTwist.s2_8_1
#print axioms LibFunctorTwist.s2_8_2
#print axioms LibFunctorTwist.s2_8_3
#print axioms LibFunctorTwist.s2_8_4
#print axioms LibFunctorTwist.s2_8_5
#print axioms LibFunctorTwist.s2_8_6
#print axioms LibFunctorTwist.s2_8_7
#print axioms LibFunctorTwist.s2_8_8
#print axioms LibFunctorTwist.s2_8_9
#print axioms LibFunctorTwist.s2_9_0
#print axioms LibFunctorTwist.s2_9_1
#print axioms LibFunctorTwist.s2_9_2
#print axioms LibFunctorTwist.s2_9_3
#print axioms LibFunctorTwist.s2_9_4
#print axioms LibFunctorTwist.s2_9_5
#print axioms LibFunctorTwist.s2_9_6
#print axioms LibFunctorTwist.s2_9_7
#print axioms LibFunctorTwist.s2_9_8
#print axioms LibFunctorTwist.s2_9_9
#print axioms LibFunctorTwist.ext2_smul
#print axioms LibFunctorTwist.ext3_smul
#print axioms LibFunctorTwist.sym2_smul
#print axioms LibFunctorTwist.twist_gen

/-
  lib/RSTriSplit.lean — T46 shared library, cycle 541 (G218, G222): twist decomposition of upper-triangular RS, swapped CG.

  Any commutative ring:
    rs_split    T (n×n), U (m×m) upper triangular: L(T⊗U) = Π_{a<n} L(T_aa · U)   (L(π × σ) = Π_a L(σ ⊗ |α_a|), KronTri + TwistLocal)
    cg_tri_swap A 2×2 upper triangular: L(Sym²A ⊗ A) = L(Sym³A)(1 − a·ad x)(1 − d·ad x)   (KronDsumR.kron_comm_euler + CGTri)
  Lean 4 core only, no axioms.
-/
import lib.TwistLocal
import lib.KronDsumR

namespace LibRSTriSplit
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibKron LibKronDetGen LibSym2 LibSym3

variable {R : Type} (K : CRing R)

/-- **L(T⊗U) = Π_a L(T_aa·U).** -/
theorem rs_split (n m' : Nat) (T U : Nat → Nat → R)
    (hT : ∀ i j, j < i → i < n → T i j = K.zero) (hU : ∀ i j, j < i → i < m' + 1 → U i j = K.zero) (x : R) :
    det K (n * (m' + 1)) (imx K (fl (m' + 1) (kron K T U)) x)
      = prodN K (fun a => det K (m' + 1) (imx K (fun i j => K.mul (T a a) (U i j)) x)) n := by
  rw [LibKronTri.kron_tri_euler K n m' T U x hT hU]
  exact LibKronTri.prodN_ext K n _ _ (fun a _ => (LibTwistLocal.twist_tri K (T a a) (m' + 1) U hU x).symm)

/-- **L(Sym²A ⊗ A) = L(Sym³A)(1 − a·ad x)(1 − d·ad x)** (A upper triangular). -/
theorem cg_tri_swap (A : Nat → Nat → R) (h10 : A 1 0 = K.zero) (x : R) :
    det K (3 * 2) (imx K (fl 2 (kron K (s2 K A) A)) x)
      = K.mul (det K 4 (imx K (s3 K A) x))
          (K.mul (K.add K.one (K.neg (K.mul (K.mul (A 0 0) (K.mul (A 0 0) (A 1 1))) x)))
            (K.add K.one (K.neg (K.mul (K.mul (A 1 1) (K.mul (A 0 0) (A 1 1))) x)))) :=
  (LibKronDsumR.kron_comm_euler K 1 2 A (s2 K A) x).symm.trans (LibCGTri.cg_tri K A h10 x)

end LibRSTriSplit

#print axioms LibRSTriSplit.rs_split
#print axioms LibRSTriSplit.cg_tri_swap

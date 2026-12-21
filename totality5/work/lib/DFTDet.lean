/-
  lib/DFTDet.lean — T46 shared library, cycle 388 (G65): determinant of the DFT matrix.

  Integral domain, ζ of order N, ζζ' = 1, F_{ij} = ζ^{ij}, F'_{ij} = ζ'^{ij}:
    det_FF       det F · det F' = N^N
    pw_ne        a ≠ 0 ⇒ a^k ≠ 0   (NoZD)
    det_F_ne     N ≠ 0 (as a field element) ⇒ det F ≠ 0
  (DetMul.det_mul, DetScale.det_smul, DFTMatrix.dft_inv.)
  Lean 4 core only, no axioms.
-/
import lib.CompanionCH3

namespace LibDFTDet
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix

variable {L : Type} (K : CRing L)

theorem pw_ne (hK : NoZD K) (h10 : K.one ≠ K.zero) (a : L) (ha : a ≠ K.zero) : ∀ k, pw K a k ≠ K.zero
  | 0 => h10
  | k + 1 => LibNoZD.mul_ne K hK (pw_ne hK h10 a ha k) ha

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **det F · det F' = N^N.** -/
theorem det_FF : K.mul (det K N (dft K ζ)) (det K N (dft K ζ')) = pw K (castN K N) N := by
  rw [← LibDetMul.det_mul]
  refine Eq.trans (det_ext K N (fun i k => mmul (toSemi K) N (dft K ζ) (dft K ζ') i k)
    (fun i k => K.mul (castN K N) (idM K i k)) (fun i k hi hk => by
      show mmul (toSemi K) N (dft K ζ) (dft K ζ') i k = _
      rw [dft_inv K hK h10 hz hzz hi hk]; exact K.mul_comm _ _)) ?_
  rw [LibDetScale.det_smul, det_ident]; lib_ring

include hK h10 hz hzz in
/-- **N ≠ 0 ⇒ det F ≠ 0.** -/
theorem det_F_ne (hN : castN K N ≠ K.zero) : det K N (dft K ζ) ≠ K.zero := fun e => by
  have := det_FF K hK h10 hz hzz
  rw [e, show K.mul K.zero (det K N (dft K ζ')) = K.zero by lib_ring] at this
  exact pw_ne K hK h10 _ hN N this.symm

end LibDFTDet

#print axioms LibDFTDet.pw_ne
#print axioms LibDFTDet.det_FF
#print axioms LibDFTDet.det_F_ne

/-
  lib/DFTVand.lean — T46 shared library, cycle 392 (G70): Vandermonde form of the DFT determinant.

  Integral domain, ζ of order N, ζζ' = 1:
    dft_vand    det F = vp (ζ^·) N = Π_{i<j<N} (ζ^j − ζ^i)       (F_ij = (ζ^i)^j is Vandermonde)
    dft_ne      det F ≠ 0                                           (even if N is 0 in the field)
  (VandDet.vand_det, FinFourier.pw_inj_lt.)
  Lean 4 core only, no axioms.
-/
import lib.ChiPairs
import lib.VandDet

namespace LibDFTVand
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix

variable {L : Type} (K : CRing L)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
theorem distinct : ∀ i j, i < N → j < N → i ≠ j → pw K ζ i ≠ pw K ζ j :=
  fun _ _ hi hj hij e => hij (LibFinFourier.pw_inj_lt K hK h10 hz hzz hi hj e)

include hK h10 hz hzz in
/-- **det F = Π_{i<j}(ζ^j − ζ^i)** (vp form). -/
theorem dft_vand : det K N (dft K ζ) = LibVandDet.vp K (fun i => pw K ζ i) N :=
  LibVandDet.vand_det K hK N (fun i => pw K ζ i) (distinct K hK h10 hz hzz)

include hK h10 hz hzz in
/-- **det F ≠ 0.** -/
theorem dft_ne : det K N (dft K ζ) ≠ K.zero :=
  LibVandDet.vand_ne K hK h10 N (fun i => pw K ζ i) (distinct K hK h10 hz hzz)

end LibDFTVand

#print axioms LibDFTVand.dft_vand
#print axioms LibDFTVand.dft_ne

#print axioms LibDFTVand.distinct

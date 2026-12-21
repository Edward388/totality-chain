/-
  lib/DFTMatrix.lean — T46 shared library, cycle 384 (G59): inverse of the DFT matrix.

  Integral domain, ζ of order N, ζζ' = 1, F_{ij} = ζ^{ij} = (ζ^i)^j, F'_{ij} = ζ'^{ij}:
    dft_inv     i, k < N ⇒ (F F')_{ik} = N [i = k]
    dft_inv'    i, k < N ⇒ (F' F)_{ik} = N [i = k]
  (Matrix version of FinFourier.orth.)
  Lean 4 core only, no axioms.
-/
import lib.ConsecRes

namespace LibDFTMatrix
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd

variable {L : Type} (K : CRing L)

def dft (z : L) : Nat → Nat → L := fun i j => pw K (pw K z i) j

theorem entry (a b : L) (i k j : Nat) :
    K.mul (dft K a i j) (dft K b j k) = pw K (K.mul (pw K a i) (pw K b k)) j := by
  show K.mul (pw K (pw K a i) j) (pw K (pw K b j) k) = _
  rw [← LibEuler.pw_mul_r K b j k, Nat.mul_comm j k, LibEuler.pw_mul_r K b k j, LibCentralBinom2.pw_mul]

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hK h10 hz hzz in
/-- **F F' = N I.** -/
theorem dft_inv {i k : Nat} (hi : i < N) (hk : k < N) :
    mmul (toSemi K) N (dft K ζ) (dft K ζ') i k = K.mul (indK (toSemi K) (decide (i = k))) (castN K N) := by
  show sum (toSemi K) (fun j => K.mul (dft K ζ i j) (dft K ζ' j k)) (rng N) = _
  rw [sum_ext (toSemi K) _ _ (entry K ζ ζ' i k)]
  exact LibFinFourier.orth K hK h10 hz hzz hi hk

include hK h10 hz hzz in
/-- **F' F = N I.** -/
theorem dft_inv' {i k : Nat} (hi : i < N) (hk : k < N) :
    mmul (toSemi K) N (dft K ζ') (dft K ζ) i k = K.mul (indK (toSemi K) (decide (i = k))) (castN K N) := by
  show sum (toSemi K) (fun j => K.mul (dft K ζ' i j) (dft K ζ j k)) (rng N) = _
  rw [sum_ext (toSemi K) _ (fun j => pw K (K.mul (pw K ζ k) (pw K ζ' i)) j) (fun j => by
    rw [entry K ζ' ζ i k j, K.mul_comm])]
  rw [LibFinFourier.orth K hK h10 hz hzz hk hi,
    LibGS.decide_congr (p := k = i) (q := i = k) Eq.symm Eq.symm]

end LibDFTMatrix

#print axioms LibDFTMatrix.entry
#print axioms LibDFTMatrix.dft_inv
#print axioms LibDFTMatrix.dft_inv'

/-
  lib/CircDiag.lean — T46 shared library, cycle 389 (G64): the DFT diagonalizes circulant matrices.

  Integral domain, ζ of order N, ζζ' = 1, c of period N, Circ_{ij} = c(j + (N − i)), λ_k = Σ_l c_l ζ^{kl}:
    circ_F      j, k < N ⇒ (Circ F)_{jk} = λ_k F_{jk}
    diag        i, k < N ⇒ (F' Circ F)_{ik} = λ_k · N [i = k]
  (Circulant.circ_eig at w = ζ^k, then DFTMatrix.dft_inv'.)
  Lean 4 core only, no axioms.
-/
import lib.DFTDet

namespace LibCircDiag
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibOrd LibDet LibDFTMatrix

variable {L : Type} (K : CRing L)

def circ (c : Nat → L) (N : Nat) : Nat → Nat → L := fun i j => c (j + (N - i))

def lam (c : Nat → L) (ζ : L) (N k : Nat) : L := sum (toSemi K) (fun l => K.mul (c l) (pw K (pw K ζ k) l)) (rng N)

theorem swap_pw (ζ : L) (j k : Nat) : pw K (pw K ζ j) k = pw K (pw K ζ k) j := by
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r]

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) {N : Nat} {ζ ζ' : L} (hz : IsOrd (toSemi K) ζ N) (hzz : K.mul ζ ζ' = K.one)

include hz in
theorem circ_F (c : Nat → L) (hc : ∀ m, c (m + N) = c m) {j k : Nat} (hj : j < N) :
    mmul (toSemi K) N (circ c N) (dft K ζ) j k = K.mul (lam K c ζ N k) (dft K ζ j k) := by
  have hzN : pw K ζ N = K.one := (LibCharFF.pw_eq' K ζ N).symm.trans hz.2.1
  have hw : pw K (pw K ζ k) N = K.one := by
    rw [swap_pw, hzN, LibFinFourier.pw_one]
  show sum (toSemi K) (fun l => K.mul (c (l + (N - j))) (pw K (pw K ζ l) k)) (rng N) = K.mul (lam K c ζ N k) (pw K (pw K ζ j) k)
  rw [sum_ext (toSemi K) _ _ (fun l => by rw [swap_pw K ζ l k]), swap_pw K ζ j k]
  exact LibCirculant.circ_eig K N (pw K ζ k) hw c hc j hj

include hK h10 hz hzz in
/-- **F' Circ F = N · diag(λ).** -/
theorem diag (c : Nat → L) (hc : ∀ m, c (m + N) = c m) {i k : Nat} (hi : i < N) (hk : k < N) :
    mmul (toSemi K) N (dft K ζ') (mmul (toSemi K) N (circ c N) (dft K ζ)) i k
      = K.mul (lam K c ζ N k) (K.mul (indK (toSemi K) (decide (i = k))) (castN K N)) := by
  show sum (toSemi K) (fun j => K.mul (dft K ζ' i j) (mmul (toSemi K) N (circ c N) (dft K ζ) j k)) (rng N) = _
  rw [sum_ext_mem (toSemi K) _ (fun j => K.mul (lam K c ζ N k) (K.mul (dft K ζ' i j) (dft K ζ j k))) (rng N)
    (fun j hj => by
      rw [circ_F K hz c hc (LibBinom.mem_rng hj)]
      show K.mul _ (K.mul _ _) = K.mul _ (K.mul _ _); lib_ring)]
  refine Eq.trans (mul_sum (toSemi K) (lam K c ζ N k) (fun j => K.mul (dft K ζ' i j) (dft K ζ j k)) (rng N)).symm ?_
  show K.mul (lam K c ζ N k) (mmul (toSemi K) N (dft K ζ') (dft K ζ) i k) = _
  rw [dft_inv' K hK h10 hz hzz hi hk]

end LibCircDiag

#print axioms LibCircDiag.circ_F
#print axioms LibCircDiag.diag

#print axioms LibCircDiag.swap_pw

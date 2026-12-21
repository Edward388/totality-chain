/-
  lib/TPSymHomog.lean — T46 shared library, cycle 767 (G679, G680): Dirichlet coefficients of Sym^m and power local factors (triangularizable).

    coeff_inv_pow   [X^k] det(I − X·A^e)⁻¹ = h_k(t^e)                 (any n)
    coeff_inv_s2    2×2: [X^k] det(I − X·Sym²A)⁻¹ = h_k(t₀², t₀t₁, t₁²)
    coeff_inv_s3    2×2: [X^k] det(I − X·Sym³A)⁻¹ = h_k(t₀³, t₀²t₁, t₀t₁², t₁³)
  Lean 4 core only, no axioms.
-/
import lib.TPRSHomog

namespace LibTPSymHomog
open DetChain LibRing LibSum LibDet LibMat LibSym2 LibSym3 LibTPoly LibTPChar LibTPInv

variable {R : Type} (K : CRing R)

/-- **[X^k] det(I − X·A^e)⁻¹ = h_k(t^e).** -/
theorem coeff_inv_pow (N n k e : Nat) (hk : k ≤ N) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n → LibCharTrz.cj K n P A Q i j = K.zero) :
    coeff K N (tinv K N (det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (mpow (toSemi K) n A e i j)) (X K N)))) k
      = LibTPHomog.hseq K (fun i => pw K (LibCharTrz.cj K n P A Q i i) e) n k := by
  have hQP := LibCharPowDiag.qp_of_pq K n P Q hPQ
  have hTe : ∀ i j, j < i → i < n → LibCharTrz.cj K n P (mpow (toSemi K) n A e) Q i j = K.zero := fun i j h hi =>
    (LibTracePowSim.pow_conj K _ P A Q hPQ hQP e i j hi (Nat.lt_trans h hi)).symm.trans ((LibTriPow.tri_pow K _ _ hT e).1 i j h hi)
  rw [LibTPHomog.coeff_inv_det K N n k hk _ P Q hPQ hTe]
  apply LibTPRSHomog.hseq_ext; intro i hi
  exact (LibTracePowSim.pow_conj K _ P A Q hPQ hQP e i i hi hi).symm.trans ((LibTriPow.tri_pow K _ _ hT e).2 i hi)

/-- **2×2: [X^k] det(I − X·Sym²A)⁻¹ = h_k(t₀², t₀t₁, t₁²).** -/
theorem coeff_inv_s2 (N k : Nat) (hk : k ≤ N) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (h10 : LibCharTrz.cj K 2 P A Q 1 0 = K.zero) :
    coeff K N (tinv K N (det (tpR K N) 3 (LibEulerSum.imx (tpR K N) (fun i j => iota K N (s2 K A i j)) (X K N)))) k
      = LibTPHomog.hseq K (LibCharSymDiag.g2 K (fun i => LibCharTrz.cj K 2 P A Q i i)) 3 k := by
  have hT : ∀ i j, j < i → i < 3 → LibCharTrz.cj K 3 (s2 K P) (s2 K A) (s2 K Q) i j = K.zero := fun i j h hi =>
    (LibCharS22Diag.s2_conj3 K P A Q i j hi (Nat.lt_trans h hi)).trans (LibSym2Tri.s2_tri K _ h10 i j h hi)
  rw [LibTPHomog.coeff_inv_det K N 3 k hk _ _ _ (LibCharS22Diag.s2_pq K P Q hPQ) hT]
  apply LibTPRSHomog.hseq_ext; intro i hi
  exact (LibCharS22Diag.s2_conj3 K P A Q i i hi hi).trans (LibCharTriSym.s2_diag_tri K _ h10 i hi)

/-- **2×2: [X^k] det(I − X·Sym³A)⁻¹ = h_k(t₀³, t₀²t₁, t₀t₁², t₁³).** -/
theorem coeff_inv_s3 (N k : Nat) (hk : k ≤ N) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < 2 → j < 2 → mmul (toSemi K) 2 P Q i j = idM K i j)
    (h10 : LibCharTrz.cj K 2 P A Q 1 0 = K.zero) :
    coeff K N (tinv K N (det (tpR K N) 4 (LibEulerSum.imx (tpR K N) (fun i j => iota K N (s3 K A i j)) (X K N)))) k
      = LibTPHomog.hseq K (LibCharSymDiag.g3 K (fun i => LibCharTrz.cj K 2 P A Q i i)) 4 k := by
  have hT : ∀ i j, j < i → i < 4 → LibCharTrz.cj K 4 (s3 K P) (s3 K A) (s3 K Q) i j = K.zero := fun i j h hi =>
    (LibCharSymKron.s3_conj4 K P A Q i j hi (Nat.lt_trans h hi)).trans (LibSym3Tri.s3_tri K _ h10 i j h hi)
  rw [LibTPHomog.coeff_inv_det K N 4 k hk _ _ _ (LibCharSymKron.s3_pq K P Q hPQ) hT]
  apply LibTPRSHomog.hseq_ext; intro i hi
  exact (LibCharSymKron.s3_conj4 K P A Q i i hi hi).trans (LibCharTriSym.s3_diag_tri K _ h10 i hi)

end LibTPSymHomog

#print axioms LibTPSymHomog.coeff_inv_pow
#print axioms LibTPSymHomog.coeff_inv_s2
#print axioms LibTPSymHomog.coeff_inv_s3

/-
  lib/TPHomog.lean — T46 shared library, cycle 765 (G677): coefficients of the inverse of a local factor = complete homogeneous symmetric polynomials h_k (triangularizable, any n).

    hseq t n       h_k(t₀, …, t_{n−1}):  h(t, t') = (t^j) ∗ h(t')  (recursion), h() = δ₀
    prod_geom      Π_{i<n} (1 − t_iX)⁻¹ = build(h(t))
    inv_det_trz    PQ = I, PAQ upper triangular ⇒ det(I − X·ιA)⁻¹ = build(h(t))
    coeff_inv_det  [X^k] det(I − X·ιA)⁻¹ = h_k(t)   (k ≤ N; Dirichlet coefficients of the L-factor a(p^k) = h_k(Satake parameters))
  Lean 4 core only, no axioms.
-/
import lib.TPHecke

namespace LibTPHomog
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPLocal LibTPGeom

variable {R : Type} (K : CRing R)

def hseq (t : Nat → R) : Nat → Nat → R
  | 0 => dl K K.one
  | n + 1 => fun k => cv K (pw K (t 0)) (hseq (fun i => t (i + 1)) n) k

theorem mul_build (N : Nat) (f g : Nat → R) : (tpR K N).mul (build N f) (build N g) = build N (fun k => cv K f g k) :=
  build_ext N _ _ (fun k hk => by
    show cv K (coeff K N (build N f)) (coeff K N (build N g)) k = cv K f g k
    rw [cv_build_l K N _ _ k hk, cv_build_r K N _ _ k hk])

/-- **Π (1 − t_iX)⁻¹ = Σ h_k(t) X^k.** -/
theorem prod_geom (N : Nat) : ∀ (n : Nat) (t : Nat → R),
    LibCircDet.prodN (tpR K N) (fun i => tinv K N (fac K N (t i))) n = build N (hseq K t n)
  | 0, _ => rfl
  | n + 1, t => by
    show (tpR K N).mul (tinv K N (fac K N (t 0))) (LibCircDet.prodN (tpR K N) (fun i => tinv K N (fac K N (t (i + 1)))) n) = _
    rw [tinv_fac, prod_geom N n (fun i => t (i + 1)), mul_build]
    rfl

/-- **Triangularizable: det(I − X·ιA)⁻¹ = Σ h_k(t) X^k.** -/
theorem inv_det_trz (N n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → LibMat.mmul (LibSum.toSemi K) n P Q i j = LibDet.idM K i j)
    (hT : ∀ i j, j < i → i < n → LibCharTrz.cj K n P A Q i j = K.zero) :
    tinv K N (LibDet.det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N)))
      = build N (hseq K (fun i => LibCharTrz.cj K n P A Q i i) n) := by
  have h0 : coeff K N (LibDet.det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N))) 0 = K.one := by
    rw [LibTPHecke.coeff_char_all K N n 0 (Nat.zero_le N), LibCharPolyC.c0]; show K.mul K.one K.one = K.one; lib_ring
  refine inv_unique (tpR K N) _ _ _ (mul_tinv K N _ h0) ?_
  rw [← prod_geom K N n]
  exact local_inv K N n A P Q hPQ hT

/-- **Dirichlet coefficients a(p^k) = h_k(t).** -/
theorem coeff_inv_det (N n k : Nat) (hk : k ≤ N) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → LibMat.mmul (LibSum.toSemi K) n P Q i j = LibDet.idM K i j)
    (hT : ∀ i j, j < i → i < n → LibCharTrz.cj K n P A Q i j = K.zero) :
    coeff K N (tinv K N (LibDet.det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N)))) k
      = hseq K (fun i => LibCharTrz.cj K n P A Q i i) n k := by
  rw [inv_det_trz K N n A P Q hPQ hT, coeff_build K N _ k hk]

end LibTPHomog

#print axioms LibTPHomog.prod_geom
#print axioms LibTPHomog.inv_det_trz
#print axioms LibTPHomog.coeff_inv_det

#print axioms LibTPHomog.mul_build

/-
  lib/TPLocal.lean — T46 shared library, cycle 762 (G675): inverse of the local factor 1/det(I − XA) = Π 1/(1 − t_iX) (triangularizable).

    fac t          1 − ι(t)·X ∈ TP N;  coeff_fac0: constant term 1
    det_trz        PQ = I, PAQ upper triangular within the size ⇒ det(I − X·ιA) = Π_i fac(t_i)   (in TP N)
    prod_inv       each f_i·g_i = 1 ⇒ Π f_i · Π g_i = 1
    local_inv      det(I − X·ιA) · Π_i fac(t_i)⁻¹ = 1   (Dirichlet coefficients of the L-factor = coefficients of Π of geometric series)
  Lean 4 core only, no axioms.
-/
import lib.TPInv
import lib.TriEuler

namespace LibTPLocal
open DetChain LibRing LibSum LibDet LibMat LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv

variable {R : Type} (K : CRing R)

def fac (N : Nat) (t : R) : TP R N := (tpR K N).add (tpR K N).one ((tpR K N).neg ((tpR K N).mul (iota K N t) (X K N)))

theorem coeff_fac0 (N : Nat) (t : R) : coeff K N (fac K N t) 0 = K.one := by
  have h0 : 0 ≤ N := Nat.zero_le N
  show coeff K N (build N (fun k => K.add (coeff K N (tpR K N).one k) (coeff K N ((tpR K N).neg ((tpR K N).mul (iota K N t) (X K N))) k))) 0 = K.one
  rw [coeff_build K N _ 0 h0]
  show K.add (coeff K N (build N (dl K K.one)) 0) (coeff K N (build N (fun k => K.neg (coeff K N ((tpR K N).mul (iota K N t) (X K N)) k))) 0) = K.one
  rw [coeff_build K N _ 0 h0, coeff_build K N _ 0 h0, coeff_mul K N _ _ 0 h0]
  show K.add K.one (K.neg (K.mul (coeff K N (build N (dl K t)) 0) (coeff K N (build N (sh K (dl K K.one))) 0))) = K.one
  rw [coeff_build K N _ 0 h0, coeff_build K N _ 0 h0]
  show K.add K.one (K.neg (K.mul t K.zero)) = K.one
  lib_ring

/-- **det(I − X·ιA) = Π(1 − t_iX) (triangularizable, in TP).** -/
theorem det_trz (N n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n → LibCharTrz.cj K n P A Q i j = K.zero) :
    det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N))
      = LibCircDet.prodN (tpR K N) (fun i => fac K N (LibCharTrz.cj K n P A Q i i)) n := by
  have hPQT : ∀ i j, i < n → j < n → mmul (toSemi (tpR K N)) n (fun a b => iota K N (P a b)) (fun a b => iota K N (Q a b)) i j = idM (tpR K N) i j :=
    fun i j hi hj => by
      rw [← LibCharSim.mmul_map K N n P Q i j, hPQ i j hi hj]
      exact LibDetHom.idM_map K (tpR K N) (iota K N) (iota_add K N) (iota_mul K N) (iota_neg K N) (iota_zero K N) (iota_one K N) i j
  refine (LibSimInv.det_sim (tpR K N) n (fun a b => iota K N (P a b)) (fun a b => iota K N (A a b)) (fun a b => iota K N (Q a b)) (X K N) hPQT).symm.trans ?_
  refine Eq.trans (det_ext (tpR K N) n _ (LibEulerSum.imx (tpR K N) (fun a b => iota K N (LibCharTrz.cj K n P A Q a b)) (X K N))
    (fun i j _ _ => ?_)) ?_
  · show (tpR K N).add (idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) _))
      = (tpR K N).add (idM (tpR K N) i j) ((tpR K N).neg ((tpR K N).mul (X K N) (iota K N (LibCharTrz.cj K n P A Q i j))))
    rw [LibCharKron.mmul3_map K N n P A Q i j]
  · refine Eq.trans (LibTriEuler.tri_euler (tpR K N) _ (X K N) n (fun i j h hi => by
      show iota K N (LibCharTrz.cj K n P A Q i j) = (tpR K N).zero
      rw [hT i j h hi]; exact iota_zero K N)) ?_
    show LibCircDet.prodN (tpR K N) (fun i => (tpR K N).add (tpR K N).one ((tpR K N).neg ((tpR K N).mul (iota K N (LibCharTrz.cj K n P A Q i i)) (X K N)))) n = _
    rfl

theorem prod_inv {S : Type} (L : CRing S) : ∀ (n : Nat) (f g : Nat → S), (∀ i, L.mul (f i) (g i) = L.one) →
    L.mul (LibCircDet.prodN L f n) (LibCircDet.prodN L g n) = L.one
  | 0, _, _, _ => L.one_mul L.one
  | n + 1, f, g, h => inv_mul L _ _ _ _ (h 0) (prod_inv L n (fun k => f (k + 1)) (fun k => g (k + 1)) (fun i => h (i + 1)))

/-- **Inverse of the local factor: det(I − X·ιA) · Π (1 − t_iX)⁻¹ = 1.** -/
theorem local_inv (N n : Nat) (A P Q : Nat → Nat → R)
    (hPQ : ∀ i j, i < n → j < n → mmul (toSemi K) n P Q i j = idM K i j)
    (hT : ∀ i j, j < i → i < n → LibCharTrz.cj K n P A Q i j = K.zero) :
    (tpR K N).mul (det (tpR K N) n (LibEulerSum.imx (tpR K N) (fun i j => iota K N (A i j)) (X K N)))
      (LibCircDet.prodN (tpR K N) (fun i => tinv K N (fac K N (LibCharTrz.cj K n P A Q i i))) n) = (tpR K N).one := by
  rw [det_trz K N n A P Q hPQ hT]
  exact prod_inv (tpR K N) n _ _ (fun i => mul_tinv K N _ (coeff_fac0 K N _))

end LibTPLocal

#print axioms LibTPLocal.coeff_fac0
#print axioms LibTPLocal.det_trz
#print axioms LibTPLocal.local_inv

#print axioms LibTPLocal.prod_inv

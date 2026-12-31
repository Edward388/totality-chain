/-
  lib/TPGeom.lean — T46 shared library, cycle 763 (G674b): geometric series (1 − tX)⁻¹ = Σ t^k X^k (truncated polynomial ring).

    coeff_fac       coefficients of (1 − tX): δ₀ − t·δ₁
    fac_geom        (1 − tX) · build(t^k) = 1
    tinv_fac        (1 − tX)⁻¹ = build(t^k),  coeff_tinv_fac: k ≤ N ⇒ [X^k](1 − tX)⁻¹ = t^k
  Lean 4 core only, no axioms.
-/
import lib.TPLocal

namespace LibTPGeom
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPChar LibTPInv LibTPLocal

variable {R : Type} (K : CRing R)

def sfac (t : R) : Nat → R := fun k => K.add (dl K K.one k) (K.neg (K.mul t (sh K (dl K K.one) k)))

theorem coeff_fac (N : Nat) (t : R) (k : Nat) (hk : k ≤ N) : coeff K N (fac K N t) k = sfac K t k := by
  show coeff K N (build N (fun k => K.add (coeff K N (tpR K N).one k) (coeff K N ((tpR K N).neg ((tpR K N).mul (iota K N t) (X K N))) k))) k = _
  rw [coeff_build K N _ k hk]
  show K.add (coeff K N (build N (dl K K.one)) k) (coeff K N (build N (fun k => K.neg (coeff K N ((tpR K N).mul (iota K N t) (X K N)) k))) k) = _
  rw [coeff_build K N _ k hk, coeff_build K N _ k hk, coeff_mul K N _ _ k hk]
  show K.add (dl K K.one k) (K.neg (cv K (coeff K N (build N (dl K t))) (coeff K N (build N (sh K (dl K K.one)))) k)) = _
  rw [cv_build_l K N _ _ k hk, cv_build_r K N _ _ k hk, cv_comm, cv_dl_r]
  show K.add _ (K.neg (K.mul (sh K (dl K K.one) k) t)) = K.add _ (K.neg (K.mul t (sh K (dl K K.one) k)))
  rw [K.mul_comm]

theorem cv_sfac (t : R) : ∀ k, cv K (sfac K t) (pw K t) k = dl K K.one k
  | 0 => by show K.mul (K.add K.one (K.neg (K.mul t K.zero))) K.one = K.one; lib_ring
  | k + 1 => by
    show K.add (K.mul (sfac K t 0) (pw K t (k + 1))) (cv K (fun i => sfac K t (i + 1)) (pw K t) k) = K.zero
    rw [cv_ext K k (fun i => sfac K t (i + 1)) (dl K (K.neg t)) (pw K t) (pw K t) (fun i => by
      cases i with
      | zero => show K.add K.zero (K.neg (K.mul t K.one)) = K.neg t; lib_ring
      | succ i => show K.add K.zero (K.neg (K.mul t K.zero)) = K.zero; lib_ring) (fun _ => rfl),
      cv_comm, cv_dl_r]
    show K.add (K.mul (K.add K.one (K.neg (K.mul t K.zero))) (K.mul (pw K t k) t)) (K.mul (pw K t k) (K.neg t)) = K.zero
    generalize pw K t k = p; lib_ring

/-- **(1 − tX) · Σ t^k X^k = 1.** -/
theorem fac_geom (N : Nat) (t : R) : (tpR K N).mul (fac K N t) (build N (pw K t)) = (tpR K N).one :=
  build_ext N _ _ (fun k hk => by
    show cv K (coeff K N (fac K N t)) (coeff K N (build N (pw K t))) k = dl K K.one k
    rw [cv_build_r K N _ _ k hk, LibTraceDet.cv_congr_le K k _ (sfac K t) _ _ (fun i hi => coeff_fac K N t i (Nat.le_trans hi hk)) (fun _ _ => rfl)]
    exact cv_sfac K t k)

/-- **(1 − tX)⁻¹ = Σ t^k X^k.** -/
theorem tinv_fac (N : Nat) (t : R) : tinv K N (fac K N t) = build N (pw K t) :=
  inv_unique (tpR K N) _ _ _ (mul_tinv K N _ (coeff_fac0 K N t)) (fac_geom K N t)

theorem coeff_tinv_fac (N : Nat) (t : R) (k : Nat) (hk : k ≤ N) : coeff K N (tinv K N (fac K N t)) k = pw K t k := by
  rw [tinv_fac]; exact coeff_build K N _ k hk

end LibTPGeom

#print axioms LibTPGeom.fac_geom
#print axioms LibTPGeom.tinv_fac
#print axioms LibTPGeom.coeff_tinv_fac

#print axioms LibTPGeom.coeff_fac
#print axioms LibTPGeom.cv_sfac

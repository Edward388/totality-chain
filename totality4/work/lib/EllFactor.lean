/-
  lib/EllFactor.lean — T46 shared library (G1654): ℓ = u·(1 − ζ)^(ℓ−1) in ℤ[ζ_ℓ] with u a unit (ℓ = n + 2 prime, n ≥ 1).

    sig_pi        σ_a(1 − ζ) = 1 − ζ^a = (1 − ζ)·(1 + ζ + … + ζ^(a−1))
    pF_mul_const  Π (x·g_j) = x^k · Π g_j
    pF_unit       a product of units is a unit
    ell_factor    ℓ = (1 − ζ)^(ℓ−1)·u, u·v = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConjProd
import lib.CycUnit
import lib.NormOneMinus

namespace LibEllFactor
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibNormPhi LibVandEval LibRootUnity

section Gen
variable {R : Type} (K : CRing R)

theorem pF_mul_const (x : R) : ∀ k (g : Nat → R), pF K (fun j => K.mul x (g j)) k = K.mul (pw K x k) (pF K g k)
  | 0, _ => by show K.one = K.mul K.one K.one; lib_ring
  | k + 1, g => by
    show K.mul (K.mul x (g 0)) (pF K (fun i => K.mul x (g (i + 1))) k) = K.mul (K.mul (pw K x k) x) (K.mul (g 0) (pF K (fun i => g (i + 1)) k))
    rw [pF_mul_const x k (fun i => g (i + 1))]
    generalize pw K x k = a; generalize g 0 = b; generalize pF K (fun i => g (i + 1)) k = c; lib_ring

theorem pF_unit : ∀ k (g : Nat → R), (∀ j, j < k → ∃ v, K.mul (g j) v = K.one) → ∃ v, K.mul (pF K g k) v = K.one
  | 0, _, _ => ⟨K.one, by show K.mul K.one K.one = K.one; lib_ring⟩
  | k + 1, g, h => by
    obtain ⟨v0, h0⟩ := h 0 (Nat.succ_pos k)
    obtain ⟨v, hv⟩ := pF_unit k (fun i => g (i + 1)) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
    refine ⟨K.mul v0 v, ?_⟩
    show K.mul (K.mul (g 0) (pF K (fun i => g (i + 1)) k)) (K.mul v0 v) = K.one
    have e : K.mul (K.mul (g 0) (pF K (fun i => g (i + 1)) k)) (K.mul v0 v)
        = K.mul (K.mul (g 0) v0) (K.mul (pF K (fun i => g (i + 1)) k) v) := by
      generalize g 0 = a; generalize pF K (fun i => g (i + 1)) k = b; lib_ring
    rw [e, h0, hv]; lib_ring

end Gen

variable (n : Nat)

theorem sig_pi (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) :
    sig n a (LibNormOneMinus.oneSubT n) = (phiR n).mul (LibNormOneMinus.oneSubT n) (geoS (phiR n) (tt LibInt.intR n) a) := by
  have hh := sig_hom n hn a b q hab
  show sig n a ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) = _
  rw [hh.2.2.1, LibFrobCyc.hom_neg (phiR n) (phiR n) _ hh, hh.2.1, sig_t n hn a]
  have g := geo_mul (phiR n) (tt LibInt.intR n) a
  show _ = (phiR n).mul ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) (geoS (phiR n) (tt LibInt.intR n) a)
  have e : (phiR n).mul ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) (geoS (phiR n) (tt LibInt.intR n) a)
      = (phiR n).neg ((phiR n).mul (sub (phiR n) (tt LibInt.intR n) (phiR n).one) (geoS (phiR n) (tt LibInt.intR n) a)) := by
    unfold sub; generalize geoS (phiR n) (tt LibInt.intR n) a = u; generalize tt LibInt.intR n = x; lib_ring
  rw [e, g]; unfold sub; generalize pw (phiR n) (tt LibInt.intR n) a = u; lib_ring

/-- **ℓ = (1 − ζ)^(ℓ−1)·u with u a unit.** -/
theorem ell_factor (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) :
    ∃ u v : TP Int n, (phiR n).mul u v = (phiR n).one ∧
      mono LibInt.intR n 0 (Int.ofNat (n + 2)) = (phiR n).mul (pw (phiR n) (LibNormOneMinus.oneSubT n) (n + 1)) u := by
  obtain ⟨v, hv⟩ := pF_unit (phiR n) (n + 1) (fun j => geoS (phiR n) (tt LibInt.intR n) (j + 1)) (fun j hj => by
    obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
    exact ⟨_, LibCycUnit.phi_geo_unit n hn (j + 1) b q hab⟩)
  refine ⟨_, v, hv, ?_⟩
  have hc := LibConjProd.conj_prod n hn hl (LibNormOneMinus.oneSubT n)
  rw [LibNormOneMinus.nP_one_sub_t n hn] at hc
  rw [← hc, LibConjProd.cprod, ← pF_mul_const (phiR n)]
  refine LibConjProd.pF_ext (phiR n) (n + 1) _ _ (fun j hj => ?_)
  obtain ⟨b, q, hab⟩ := LibConjProd.inv_ell n hl (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
  exact sig_pi n hn (j + 1) b q hab

end LibEllFactor

#print axioms LibEllFactor.pF_mul_const
#print axioms LibEllFactor.pF_unit
#print axioms LibEllFactor.sig_pi
#print axioms LibEllFactor.ell_factor

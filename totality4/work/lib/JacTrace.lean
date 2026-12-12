/-
  lib/JacTrace.lean — T46 shared library (G1862–G1863): the trace A + σ₂A in ℤ[ζ_3] and the conjugate cubic Jacobi sums
  (n = 1, t = ζ_3, σ₂ = complex conjugation; p = k m + 1 = 3M + 1 prime, g a primitive root).

    eis_trace     (x₀ + x₁t) + σ₂(x₀ + x₁t) = 2x₀ − x₁
    tr_sig2       A + σ₂A = 2a₀ − a₁   (a_i the coordinates of A)
    red_trace     red_z(A + σ₂A) = red_z(A) + red_z(σ₂A)
    jac_conj      J(χ₂, χ₂) = σ₂ J(χ₁, χ₁)
    jac_red_conj  red(J(χ₁,χ₁) + σ₂J(χ₁,χ₁)) = −C(2M, M)(−1)^M
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacSig
import lib.GaussFourP

namespace LibJacTrace
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit LibZp LibOrd LibRootUnity

/-- **(x₀ + x₁t) + σ₂(x₀ + x₁t) = 2x₀ − x₁.** -/
theorem eis_trace (x0 x1 : Int) :
    (phiR 1).add ((phiR 1).add (mono LibInt.intR 1 0 x0) ((phiR 1).mul (mono LibInt.intR 1 0 x1) (tt LibInt.intR 1)))
      (sig 1 2 ((phiR 1).add (mono LibInt.intR 1 0 x0) ((phiR 1).mul (mono LibInt.intR 1 0 x1) (tt LibInt.intR 1))))
      = mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.add x0 x0) (LibInt.intR.neg x1)) := by
  have hh := sig_hom 1 (Nat.le_refl 1) 2 2 1 (LibTrForm.hab_m1 1)
  have hm := LibNormHom.c0_hom LibInt.intR 1 (phig 1) (phig_supp 1)
  rw [hh.2.2.1, hh.2.2.2, LibNormGal.sig_c' 1, LibNormGal.sig_c' 1, sig_t 1 (Nat.le_refl 1),
    LibJacobiNegOne.mono_sub 1,
    show mono LibInt.intR 1 0 (LibInt.intR.add x0 x0) = (phiR 1).add (mono LibInt.intR 1 0 x0) (mono LibInt.intR 1 0 x0)
      from hm.2.2.1 _ _]
  have hG := LibGaussCyc.geo_ell_zero 1 (Nat.le_refl 1)
  unfold geoS at hG
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ] at hG
  have E1 : (phiR 1).add ((phiR 1).add ((phiR 1).add (phiR 1).zero (phiR 1).one) ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)))
      ((phiR 1).mul ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)) (tt LibInt.intR 1)) = (phiR 1).zero := hG
  show (phiR 1).add _ ((phiR 1).add _ ((phiR 1).mul _ ((phiR 1).mul ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)) (tt LibInt.intR 1)))) = _
  generalize mono LibInt.intR 1 0 x0 = A at *; generalize mono LibInt.intR 1 0 x1 = B at *
  generalize tt LibInt.intR 1 = T at *
  have e : ∀ X : TP Int 1, X = (phiR 1).add X ((phiR 1).mul B
      ((phiR 1).add ((phiR 1).add ((phiR 1).add (phiR 1).zero (phiR 1).one) ((phiR 1).mul (phiR 1).one T))
        ((phiR 1).mul ((phiR 1).mul (phiR 1).one T) T))) := fun X => by
    rw [E1]; lib_ring
  rw [e ((phiR 1).add ((phiR 1).add A A) ((phiR 1).neg B))]
  lib_ring

/-- **A + σ₂A = 2a₀ − a₁.** -/
theorem tr_sig2 (A : TP Int 1) :
    (phiR 1).add A (sig 1 2 A) = mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.add (coeff LibInt.intR 1 A 0)
      (coeff LibInt.intR 1 A 0)) (LibInt.intR.neg (coeff LibInt.intR 1 A 1))) := by
  have e := eis_trace (coeff LibInt.intR 1 A 0) (coeff LibInt.intR 1 A 1)
  rw [← LibGaussFourP.decomp1 A] at e
  exact e

/-- **red_z(A + σ₂A) = red_z(A) + red_z(σ₂A).** -/
theorem red_trace {R : Type} (K : CRing R) (hK : NoZD K) (z : R) (hz : pw K z 3 = K.one) (h1 : z ≠ K.one) (A : TP Int 1) :
    redP K 1 z ((phiR 1).add A (sig 1 2 A)) = K.add (redP K 1 z A) (redP K 1 z (sig 1 2 A)) :=
  (redP_hom K hK 1 z hz h1).2.2.1 _ _

/-- **J(χ₂, χ₂) = σ₂ J(χ₁, χ₁).** -/
theorem jac_conj (m : Nat) (g : ZN (k m)) :
    LibGaussJacobi.J (znR (k m)) (phiR 1) (LibLegSum.allZN m) (LibIndChar.chiA 1 m 2 g) (LibIndChar.chiA 1 m 2 g)
      = sig 1 2 (LibGaussJacobi.J (znR (k m)) (phiR 1) (LibLegSum.allZN m) (LibIndChar.chiA 1 m 1 g) (LibIndChar.chiA 1 m 1 g)) :=
  (LibJacSig.jac_sig 1 m (Nat.le_refl 1) 2 2 1 (LibTrForm.hab_m1 1) 1 1 g).symm

/-- **red(J + σ₂J) = −C(2M, M)(−1)^M for J = J(χ₁, χ₁).** -/
theorem jac_red_conj (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) (g : ZN (k m))
    (ho : IsOrd (toSemi (znR (k m))) g (k m)) (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)
    (hz : pw (znR (k m)) (pw (znR (k m)) g M) 3 = (znR (k m)).one) (h1 : pw (znR (k m)) g M ≠ (znR (k m)).one) :
    redP (znR (k m)) 1 (pw (znR (k m)) g M)
      ((phiR 1).add (LibGaussJacobi.J (znR (k m)) (phiR 1) (LibLegSum.allZN m) (LibIndChar.chiA 1 m 1 g) (LibIndChar.chiA 1 m 1 g))
        (sig 1 2 (LibGaussJacobi.J (znR (k m)) (phiR 1) (LibLegSum.allZN m) (LibIndChar.chiA 1 m 1 g) (LibIndChar.chiA 1 m 1 g))))
      = (znR (k m)).neg ((znR (k m)).mul (castN (znR (k m)) (LibBinom.C (M * 2) (M * 1)))
          (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (M * 1))) := by
  rw [red_trace (znR (k m)) (zp_noZD (k m) hp) _ hz h1, ← jac_conj m g,
    LibJacCong.jac_cubic_low m hp M hM g ho hgen, LibJacCong.jac_cubic_high m hp M hM g ho hgen]
  generalize (znR (k m)).neg _ = u; lib_ring

end LibJacTrace

#print axioms LibJacTrace.eis_trace
#print axioms LibJacTrace.tr_sig2
#print axioms LibJacTrace.red_trace
#print axioms LibJacTrace.jac_conj
#print axioms LibJacTrace.jac_red_conj

/-
  lib/GaussFourP.lean — T46 shared library (G1710–G1714): Gauss's theorem 4p = L² + 27M² for primes p ≡ 1 (mod 3),
  via the primary Jacobi sum in ℤ[ζ_3] (n = 1, t = ζ_3, σ_2 = complex conjugation).

    decomp1       R = r₀ + r₁ t
    eis_norm      (x₀ + x₁t)·σ₂(x₀ + x₁t) = x₀² − x₀x₁ + x₁²
    cubic_rep     p = x² − xy + y² with x ≡ −1, y ≡ 0 (mod 3)
    gauss_four_p  4p = L² + 27M² with L ≡ 1 (mod 3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacobiCubic
import lib.JacobiNegOne
import lib.GaussCyc
import lib.GaussStar
import lib.PrimeBridge
import lib.Pair59

namespace LibGaussFourP
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibRootUnity LibMod LibEulerCrit LibZp

/-- **R = r₀ + r₁ t.** -/
theorem decomp1 (R : TP Int 1) : R = (phiR 1).add (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0))
    ((phiR 1).mul (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1)) (tt LibInt.intR 1)) := by
  have h := LibQNorm.decomp_sum LibInt.intR 1 (phig 1) (phig_supp 1) (Nat.le_refl 1) R
  rw [sum_rng_succ, sum_rng_succ] at h
  refine h.trans ?_
  show (phiR 1).add ((phiR 1).add (phiR 1).zero ((phiR 1).mul (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0)) (phiR 1).one))
    ((phiR 1).mul (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1)) ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1))) = _
  generalize mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0) = A; generalize mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1) = B
  generalize tt LibInt.intR 1 = T; lib_ring

/-- **(x₀ + x₁t)·σ₂(x₀ + x₁t) = x₀² − x₀x₁ + x₁².** -/
theorem eis_norm (x0 x1 : Int) :
    (phiR 1).mul ((phiR 1).add (mono LibInt.intR 1 0 x0) ((phiR 1).mul (mono LibInt.intR 1 0 x1) (tt LibInt.intR 1)))
      (sig 1 2 ((phiR 1).add (mono LibInt.intR 1 0 x0) ((phiR 1).mul (mono LibInt.intR 1 0 x1) (tt LibInt.intR 1))))
      = mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul x0 x0) (LibInt.intR.neg (LibInt.intR.mul x0 x1)))
          (LibInt.intR.mul x1 x1)) := by
  have hh := sig_hom 1 (Nat.le_refl 1) 2 2 1 (LibTrForm.hab_m1 1)
  have hm := LibNormHom.c0_hom LibInt.intR 1 (phig 1) (phig_supp 1)
  have mM : ∀ a b : Int, mono LibInt.intR 1 0 (LibInt.intR.mul a b) = (phiR 1).mul (mono LibInt.intR 1 0 a) (mono LibInt.intR 1 0 b) :=
    fun a b => hm.2.2.2 a b
  rw [hh.2.2.1, hh.2.2.2, LibNormGal.sig_c' 1, LibNormGal.sig_c' 1, sig_t 1 (Nat.le_refl 1),
    show mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul x0 x0) (LibInt.intR.neg (LibInt.intR.mul x0 x1)))
        (LibInt.intR.mul x1 x1)) = (phiR 1).add (mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.mul x0 x0) (LibInt.intR.neg (LibInt.intR.mul x0 x1))))
        (mono LibInt.intR 1 0 (LibInt.intR.mul x1 x1)) from hm.2.2.1 _ _,
    LibJacobiNegOne.mono_sub 1, mM, mM, mM]
  have hG := LibGaussCyc.geo_ell_zero 1 (Nat.le_refl 1)
  unfold geoS at hG
  rw [sum_rng_succ, sum_rng_succ, sum_rng_succ] at hG
  have E1 : (phiR 1).add ((phiR 1).add ((phiR 1).add (phiR 1).zero (phiR 1).one) ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)))
      ((phiR 1).mul ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)) (tt LibInt.intR 1)) = (phiR 1).zero := hG
  have E2 : (phiR 1).mul ((phiR 1).mul ((phiR 1).mul (phiR 1).one ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)))
      ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1))) ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)) = (phiR 1).one :=
    tpow_ell 1 (Nat.le_refl 1) 1
  show (phiR 1).mul _ ((phiR 1).add _ ((phiR 1).mul _ ((phiR 1).mul ((phiR 1).mul (phiR 1).one (tt LibInt.intR 1)) (tt LibInt.intR 1)))) = _
  generalize mono LibInt.intR 1 0 x0 = A at *; generalize mono LibInt.intR 1 0 x1 = B at *
  generalize tt LibInt.intR 1 = T at *
  have e : ∀ X : TP Int 1, X = (phiR 1).add ((phiR 1).add X
      ((phiR 1).mul ((phiR 1).mul A B) ((phiR 1).add ((phiR 1).add ((phiR 1).add (phiR 1).zero (phiR 1).one) ((phiR 1).mul (phiR 1).one T))
        ((phiR 1).mul ((phiR 1).mul (phiR 1).one T) T))))
      ((phiR 1).mul ((phiR 1).mul B B) ((phiR 1).add ((phiR 1).mul ((phiR 1).mul ((phiR 1).mul (phiR 1).one ((phiR 1).mul (phiR 1).one T))
        ((phiR 1).mul (phiR 1).one T)) ((phiR 1).mul (phiR 1).one T)) ((phiR 1).neg (phiR 1).one))) := fun X => by
    rw [E1, E2]; lib_ring
  rw [e ((phiR 1).add ((phiR 1).add ((phiR 1).mul A A) ((phiR 1).neg ((phiR 1).mul A B))) ((phiR 1).mul B B))]
  lib_ring

theorem km_ne_two (m M : Nat) (hM : k m = 3 * M) : k m + 1 ≠ 3 := fun h => by
  have h2 : 3 * M = 2 := hM.symm.trans (Nat.succ.inj h)
  cases M with
  | zero => exact Nat.noConfusion h2
  | succ M' => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h2) : 3 * M' + 1 = 0)

/-- **p ≡ 1 (mod 3) ⇒ p = x² − xy + y² with x ≡ −1, y ≡ 0 (mod 3).** -/
theorem cubic_rep (m : Nat) (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) :
    ∃ r s : Int, Int.ofNat (k m + 1) = LibInt.intR.add (LibInt.intR.add
      (LibInt.intR.mul (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) r))
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) r)))
      (LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) r))
        (LibInt.intR.mul (Int.ofNat 3) s))))
      (LibInt.intR.mul (LibInt.intR.mul (Int.ofNat 3) s) (LibInt.intR.mul (Int.ofNat 3) s)) := by
  obtain ⟨J, hJ, R, hR⟩ := LibJacobiCubic.cubic_primary m (LibPair59.P3) hp (km_ne_two m M hM) M hM
  have hm := LibNormHom.c0_hom LibInt.intR 1 (phig 1) (phig_supp 1)
  refine ⟨coeff LibInt.intR 1 R 0, coeff LibInt.intR 1 R 1, ?_⟩
  have hJx : J = (phiR 1).add (mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0))))
      ((phiR 1).mul (mono LibInt.intR 1 0 (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 1))) (tt LibInt.intR 1)) := by
    rw [hR, show mono LibInt.intR 1 0 (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0)))
        = (phiR 1).add (mono LibInt.intR 1 0 (LibInt.intR.neg LibInt.intR.one)) (mono LibInt.intR 1 0 (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0)))
        from hm.2.2.1 _ _,
      show mono LibInt.intR 1 0 (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 0))
        = (phiR 1).mul (mono LibInt.intR 1 0 (Int.ofNat 3)) (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0)) from hm.2.2.2 _ _,
      show mono LibInt.intR 1 0 (LibInt.intR.mul (Int.ofNat 3) (coeff LibInt.intR 1 R 1))
        = (phiR 1).mul (mono LibInt.intR 1 0 (Int.ofNat 3)) (mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1)) from hm.2.2.2 _ _]
    conv => lhs; rw [decomp1 R]
    generalize mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 0) = A; generalize mono LibInt.intR 1 0 (coeff LibInt.intR 1 R 1) = B
    generalize mono LibInt.intR 1 0 (Int.ofNat 3) = C; generalize mono LibInt.intR 1 0 (LibInt.intR.neg LibInt.intR.one) = D
    generalize tt LibInt.intR 1 = T; lib_ring
  rw [hJx, eis_norm] at hJ
  exact (LibGaussStar.mono_inj 1 _ _ hJ).symm

/-- **Gauss: p ≡ 1 (mod 3) prime ⇒ 4p = L² + 27M² with L ≡ 1 (mod 3).** -/
theorem gauss_four_p (m : Nat) (hp : Prime1 (k m)) (M : Nat) (hM : k m = 3 * M) :
    ∃ L N : Int, (∃ r : Int, L = LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (Int.ofNat 3) r)) ∧
      LibInt.intR.mul (Int.ofNat 4) (Int.ofNat (k m + 1))
        = LibInt.intR.add (LibInt.intR.mul L L) (LibInt.intR.mul (Int.ofNat 27) (LibInt.intR.mul N N)) := by
  obtain ⟨r, s, h⟩ := cubic_rep m hp M hM
  refine ⟨LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (Int.ofNat 3)
      (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (Int.ofNat 2) r) (LibInt.intR.neg s)) (LibInt.intR.neg LibInt.intR.one))),
    s, ⟨_, rfl⟩, ?_⟩
  rw [h]
  show LibInt.intR.mul (LibInt.intR.add (LibInt.intR.one) (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))) _
    = LibInt.intR.add _ (LibInt.intR.mul (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
      (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
        (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)))) _)
  show LibInt.intR.mul _ (LibInt.intR.add (LibInt.intR.add
      (LibInt.intR.mul (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) r))
        (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) r)))
      (LibInt.intR.neg (LibInt.intR.mul (LibInt.intR.add (LibInt.intR.neg LibInt.intR.one) (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) r))
        (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) s))))
      (LibInt.intR.mul (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) s)
        (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one)) s)))
    = LibInt.intR.add (LibInt.intR.mul
      (LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
        (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one LibInt.intR.one) r) (LibInt.intR.neg s)) (LibInt.intR.neg LibInt.intR.one))))
      (LibInt.intR.add LibInt.intR.one (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one (LibInt.intR.add LibInt.intR.one LibInt.intR.one))
        (LibInt.intR.add (LibInt.intR.add (LibInt.intR.mul (LibInt.intR.add LibInt.intR.one LibInt.intR.one) r) (LibInt.intR.neg s)) (LibInt.intR.neg LibInt.intR.one))))) _
  lib_ring

end LibGaussFourP

#print axioms LibGaussFourP.decomp1
#print axioms LibGaussFourP.eis_norm
#print axioms LibGaussFourP.km_ne_two
#print axioms LibGaussFourP.cubic_rep
#print axioms LibGaussFourP.gauss_four_p

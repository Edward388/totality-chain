/-
  lib/CycUnit.lean — T46 shared library (G1632): cyclotomic units.
  With z^m = 1 and a·b = 1 + q·m, the element 1 + z + … + z^(a−1) = (z^a − 1)/(z − 1) is a unit whenever z − 1
  is cancellable; in ℤ[ζ_ℓ] (ℓ = n + 2) z = ζ is cancellable because (1 − ζ)·β = ℓ and ℤ[ζ_ℓ] has no ℤ-torsion.

    geo_unit        (z − 1)·X = 0 ⇒ X = 0, z^m = 1, ab = 1 + qm ⇒ geoS z a · geoS (z^a) b = 1
    phi_cancel      ℤ[ζ_ℓ]: (ζ − 1)·X = 0 ⇒ X = 0
    phi_geo_unit    ℤ[ζ_ℓ]: ab = 1 + qℓ ⇒ (1 + ζ + … + ζ^(a−1)) is a unit
    one_sub_pow     1 − ζ^a = (1 − ζ)·(1 + ζ + … + ζ^(a−1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormOneMinus
import lib.RootUnity
import lib.Euler

namespace LibCycUnit
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibQMono LibSum LibSemi LibPhiRed LibQNorm LibNormPhi
  LibRootUnity LibNormOneMinus

section Gen
variable {R : Type} (K : CRing R)

/-- **Cyclotomic units.** -/
theorem geo_unit (z : R) (hcan : ∀ X, K.mul (sub K z K.one) X = K.zero → X = K.zero) (m : Nat) (hz : pw K z m = K.one)
    (a b q : Nat) (hab : a * b = 1 + q * m) : K.mul (geoS K z a) (geoS K (pw K z a) b) = K.one := by
  have h1 : pw K z (a * b) = z := by
    rw [hab, LibEuler.pw_add_r K z 1 (q * m), Nat.mul_comm q m, LibEuler.pw_mul_r K z m q, hz, LibFermat.pw_one K q]
    show K.mul (K.mul K.one z) K.one = z; lib_ring
  have h2 : K.mul (sub K z K.one) (sub K (K.mul (geoS K z a) (geoS K (pw K z a) b)) K.one) = K.zero := by
    have e1 := geo_mul K z a
    have e2 := geo_mul K (pw K z a) b
    rw [← LibEuler.pw_mul_r K z a b, h1] at e2
    have e3 : K.mul (sub K z K.one) (sub K (K.mul (geoS K z a) (geoS K (pw K z a) b)) K.one)
        = K.add (K.mul (K.mul (sub K z K.one) (geoS K z a)) (geoS K (pw K z a) b)) (K.neg (sub K z K.one)) := by
      generalize geoS K z a = u; generalize geoS K (pw K z a) b = v; unfold sub; lib_ring
    rw [e3, e1]
    have e4 : K.mul (sub K (pw K z a) K.one) (geoS K (pw K z a) b) = sub K z K.one := e2
    rw [e4]; unfold sub; lib_ring
  have h3 := hcan _ h2
  have e5 : K.mul (geoS K z a) (geoS K (pw K z a) b)
      = K.add (sub K (K.mul (geoS K z a) (geoS K (pw K z a) b)) K.one) K.one := by
    generalize K.mul (geoS K z a) (geoS K (pw K z a) b) = u; unfold sub; lib_ring
  rw [e5, h3]; lib_ring

end Gen

/-- **ℤ[ζ_ℓ] has no ℤ-torsion against 1 − ζ: (ζ − 1)·X = 0 ⇒ X = 0.** -/
theorem phi_cancel (n : Nat) (hn : 1 ≤ n) (X : TP Int n)
    (h : (phiR n).mul (sub (phiR n) (tt LibInt.intR n) (phiR n).one) X = (phiR n).zero) : X = (phiR n).zero := by
  obtain ⟨β, hβ⟩ := one_sub_t_dvd n hn
  have hl : (phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (n + 2))) X = (phiR n).zero := by
    rw [← hβ]
    have e : (phiR n).mul ((phiR n).mul (oneSubT n) β) X
        = (phiR n).neg ((phiR n).mul β ((phiR n).mul (sub (phiR n) (tt LibInt.intR n) (phiR n).one) X)) := by
      show (phiR n).mul ((phiR n).mul ((phiR n).add (mono LibInt.intR n 0 1) ((phiR n).neg (tt LibInt.intR n))) β) X = _
      rw [show mono LibInt.intR n 0 1 = (phiR n).one from rfl]
      generalize tt LibInt.intR n = u; generalize β = v; generalize X = w; unfold sub; lib_ring
    rw [e, h]
    show (phiR n).neg ((phiR n).mul β (phiR n).zero) = (phiR n).zero
    generalize β = v; lib_ring
  refine tp_ext LibInt.intR n _ _ (fun i hi => ?_)
  have c : coeff LibInt.intR n ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (n + 2))) X) i
      = coeff LibInt.intR n (phiR n).zero i := congrArg (fun Y => coeff LibInt.intR n Y i) hl
  rw [show coeff LibInt.intR n ((phiR n).mul (mono LibInt.intR n 0 (Int.ofNat (n + 2))) X) i
      = LibInt.intR.mul (Int.ofNat (n + 2)) (coeff LibInt.intR n X i) from
    LibQNorm.coeff_cmul LibInt.intR n (phig n) (phig_supp n) _ X i] at c
  have c0 : coeff LibInt.intR n (phiR n).zero i = 0 := coeff_build LibInt.intR n _ i hi
  rw [c0] at c ⊢
  cases LibInt.int_noZD _ _ c with
  | inl e => exact absurd e (fun e' => Int.noConfusion e' (fun e'' => Nat.noConfusion e''))
  | inr e => exact e

/-- **1 − ζ^a = (1 − ζ)·(1 + ζ + … + ζ^(a−1)).** -/
theorem one_sub_pow (n : Nat) (a : Nat) :
    (phiR n).add (phiR n).one ((phiR n).neg (pw (phiR n) (tt LibInt.intR n) a))
      = (phiR n).mul ((phiR n).add (phiR n).one ((phiR n).neg (tt LibInt.intR n))) (geoS (phiR n) (tt LibInt.intR n) a) := by
  have e := geo_mul (phiR n) (tt LibInt.intR n) a
  have e' := congrArg (phiR n).neg e
  refine Eq.trans ?_ (Eq.trans (Eq.symm e') ?_)
  · generalize pw (phiR n) (tt LibInt.intR n) a = u; unfold sub; lib_ring
  · generalize geoS (phiR n) (tt LibInt.intR n) a = u; generalize tt LibInt.intR n = v; unfold sub; lib_ring

/-- **Cyclotomic units in ℤ[ζ_ℓ].** -/
theorem phi_geo_unit (n : Nat) (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) :
    (phiR n).mul (geoS (phiR n) (tt LibInt.intR n) a) (geoS (phiR n) (pw (phiR n) (tt LibInt.intR n) a) b) = (phiR n).one :=
  geo_unit (phiR n) (tt LibInt.intR n) (phi_cancel n hn) (n + 2) (LibPhiProj.t_pow_phi n hn) a b q hab

end LibCycUnit

#print axioms LibCycUnit.geo_unit
#print axioms LibCycUnit.phi_cancel
#print axioms LibCycUnit.one_sub_pow
#print axioms LibCycUnit.phi_geo_unit

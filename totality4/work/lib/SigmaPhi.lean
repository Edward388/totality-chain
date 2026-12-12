/-
  lib/SigmaPhi.lean — T46 shared library (G1643a): the automorphisms σ_a : ζ ↦ ζ^a of ℤ[ζ_ℓ] (ℓ = n + 2, n ≥ 1,
  a·b = 1 + q·ℓ), as ring endomorphisms defined by the universal property, and their reductions.

    phi_root_c    w^ℓ = 1 and w − 1 cancellable ⇒ Φ_ℓ(w) = 0
    cancel_pow    ζ^a − 1 is cancellable in ℤ[ζ_ℓ] (ζ^a − 1 = (ζ − 1)·unit)
    sig n a       σ_a = evaluation at ζ^a;   sig_hom, sig_t (σ_a ζ = ζ^a), sig_c (σ_a c = c)
    red_sig       red_z(σ_a A) = red_{z^a}(A)   (z of order ℓ in a domain, z^a ≠ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CycUnit
import lib.TracePow
import lib.NormDivP

namespace LibSigmaPhi
open DetChain LibRing LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibQuotEval LibHeckeHom LibRootUnity LibCycUnit

/-- **Φ_ℓ(w) = 0 for w^ℓ = 1 with w − 1 cancellable.** -/
theorem phi_root_c {R : Type} (K : CRing R) (n : Nat) (w : R) (hw : pw K w (n + 2) = K.one)
    (hcan : ∀ X, K.mul (sub K w K.one) X = K.zero → X = K.zero) :
    K.add (evS K (castZ K) w (phig n) (n + 1)) (pw K w (n + 1)) = K.zero := by
  have e1 : evS K (castZ K) w (phig n) (n + 1) = evS K (castZ K) w (fun _ => (1 : Int)) (n + 1) :=
    evS_ext_lt K _ _ w (n + 1) (fun i hi => phig_one n i (Nat.le_of_lt_succ hi))
  have e2 : K.add (evS K (castZ K) w (fun _ => (1 : Int)) (n + 1)) (pw K w (n + 1))
      = evS K (castZ K) w (fun _ => (1 : Int)) (n + 2) := by
    show _ = K.add (evS K (castZ K) w (fun _ => (1 : Int)) (n + 1)) (K.mul (K.add K.one K.zero) (pw K w (n + 1)))
    generalize evS K (castZ K) w (fun _ => (1 : Int)) (n + 1) = s; generalize pw K w (n + 1) = u; lib_ring
  rw [e1, e2]
  have g := geo K w (n + 2)
  rw [hw, show sub K K.one K.one = K.zero by lib_ring] at g
  exact hcan _ g

/-- **ζ^a − 1 is cancellable.** -/
theorem cancel_pow (n : Nat) (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) (X : TP Int n)
    (h : (phiR n).mul (sub (phiR n) (pw (phiR n) (tt LibInt.intR n) a) (phiR n).one) X = (phiR n).zero) : X = (phiR n).zero := by
  have hg := geo_mul (phiR n) (tt LibInt.intR n) a
  have hu := phi_geo_unit n hn a b q hab
  have h2 : (phiR n).mul (sub (phiR n) (tt LibInt.intR n) (phiR n).one) ((phiR n).mul (geoS (phiR n) (tt LibInt.intR n) a) X)
      = (phiR n).zero := by
    rw [← (phiR n).mul_assoc, hg]; exact h
  have h3 := phi_cancel n hn _ h2
  have e : X = (phiR n).mul (geoS (phiR n) (pw (phiR n) (tt LibInt.intR n) a) b)
      ((phiR n).mul (geoS (phiR n) (tt LibInt.intR n) a) X) := by
    rw [← (phiR n).mul_assoc, (phiR n).mul_comm (geoS (phiR n) (pw (phiR n) (tt LibInt.intR n) a) b), hu]
    generalize X = x; lib_ring
  rw [e, h3]; generalize geoS (phiR n) (pw (phiR n) (tt LibInt.intR n) a) b = v; lib_ring

theorem tpow_ell (n : Nat) (hn : 1 ≤ n) (a : Nat) : pw (phiR n) (pw (phiR n) (tt LibInt.intR n) a) (n + 2) = (phiR n).one := by
  rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, LibPhiProj.t_pow_phi n hn]; exact LibFermat.pw_one _ a

/-- σ_a : ζ ↦ ζ^a -/
def sig (n a : Nat) : TP Int n → TP Int n := redP (phiR n) n (pw (phiR n) (tt LibInt.intR n) a)

theorem sig_hom (n : Nat) (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2)) : IsHom (phiR n) (phiR n) (sig n a) :=
  evq_hom LibInt.intR (phiR n) (castZ (phiR n)) (castZ_hom (phiR n)) _ n (phig n) (phig_supp n)
    (phi_root_c (phiR n) n _ (tpow_ell n hn a) (cancel_pow n hn a b q hab))

theorem sig_t (n : Nat) (hn : 1 ≤ n) (a : Nat) : sig n a (tt LibInt.intR n) = pw (phiR n) (tt LibInt.intR n) a :=
  LibVandEval.evq_t LibInt.intR (phiR n) (castZ (phiR n)) (castZ_hom (phiR n)) n hn _

theorem sig_c (n a : Nat) (c : Int) : sig n a (mono LibInt.intR n 0 c) = castZ (phiR n) c :=
  LibNormDivP.evq_mono LibInt.intR (phiR n) n (castZ (phiR n)) (castZ_hom (phiR n)) _ c

/-- **red_z ∘ σ_a = red_{z^a}.** -/
theorem red_sig {R : Type} (K : CRing R) (hK : NoZD K) (n : Nat) (hn : 1 ≤ n) (a b q : Nat) (hab : a * b = 1 + q * (n + 2))
    (z : R) (hz : pw K z (n + 2) = K.one) (h1 : z ≠ K.one) (ha : pw K z a ≠ K.one) (A : TP Int n) :
    redP K n z (sig n a A) = redP K n (pw K z a) A := by
  have hza : pw K (pw K z a) (n + 2) = K.one := by
    rw [← LibEuler.pw_mul_r, Nat.mul_comm, LibEuler.pw_mul_r, hz]; exact LibFermat.pw_one K a
  refine LibFrobCyc.hom_ext LibInt.intR K n (phig n) (phig_supp n) hn (fun A => redP K n z (sig n a A)) (redP K n (pw K z a))
    (LibFrobCyc.hom_comp (phiR n) (phiR n) K _ _ (sig_hom n hn a b q hab) (redP_hom K hK n z hz h1))
    (redP_hom K hK n (pw K z a) hza ha) (fun c => ?_) ?_ A
  · show redP K n z (sig n a (mono LibInt.intR n 0 c)) = redP K n (pw K z a) (mono LibInt.intR n 0 c)
    rw [sig_c, LibFrobCyc.hom_castZ (phiR n) K _ (redP_hom K hK n z hz h1)]
    exact (LibNormDivP.evq_mono LibInt.intR K n (castZ K) (castZ_hom K) _ c).symm
  · show redP K n z (sig n a (tt LibInt.intR n)) = redP K n (pw K z a) (tt LibInt.intR n)
    rw [sig_t n hn a, LibTracePow.red_tpow K n hn hK z hz h1 a]
    exact (LibVandEval.evq_t LibInt.intR K (castZ K) (castZ_hom K) n hn _).symm

end LibSigmaPhi

#print axioms LibSigmaPhi.phi_root_c
#print axioms LibSigmaPhi.cancel_pow
#print axioms LibSigmaPhi.tpow_ell
#print axioms LibSigmaPhi.sig_hom
#print axioms LibSigmaPhi.sig_t
#print axioms LibSigmaPhi.sig_c
#print axioms LibSigmaPhi.red_sig

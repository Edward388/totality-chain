/-
  lang/Euc5Sg2Ev — T49 (ℓ = 5, degree-one primes): **σ₂ on ℤ[ζ_5] and evaluation**.
  ev_z(σ₂x) = ev_(z²)(x) when Φ_5(z) = 0: the difference is (c + d·z(z − 1))·Φ_5(z). Hence φ_z(σ(3) lift x) =
  φ_z(lift σ₂x) (CycGalEv.phz_gsig with 2·3 = 1 in 𝔽_5), and Φ_5(z²) = 0.
    ev_sg2, phi2, phz_gsig_sg2, phz_gsig_sg3
  Lean 4 core only, proofs by hand (lib_ring), concrete values by rfl, no axioms.
-/
import lang.Euc5Cj
import lang.Euc5Norm
import lang.SymG
import lib.RingTac

namespace Euc5Sg2Ev

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev
open LibRing (castZ castN)

variable {S : Type} (E : CRing S)

/-- **ev_z(σ₂x) = ev_(z²)(x)** for Φ_5(z) = 0. -/
theorem ev_sg2 (z : S) (hz : Phi E z) : ∀ x : Int × Int × Int × Int,
    evF E z (cm E (Euc5Norm.sg2 x)) = evF E (E.mul z z) (cm E x)
  | (a, b, c, d) => by
    have hz' : (E.add (E.add (E.add (E.add E.one z) (E.mul z z)) (E.mul (E.mul z z) z)) (E.mul (E.mul (E.mul z z) z) z)) = E.zero := hz
    show (E.add (E.add (E.add (castZ E (a + -c)) (E.mul (castZ E (d + -c)) z)) (E.mul (castZ E (b + -c)) (E.mul z z))) (E.mul (castZ E (-c)) (E.mul (E.mul z z) z))) = (E.add (E.add (E.add (castZ E a) (E.mul (castZ E b) (E.mul z z))) (E.mul (castZ E c) (E.mul (E.mul z z) (E.mul z z)))) (E.mul (castZ E d) (E.mul (E.mul (E.mul z z) (E.mul z z)) (E.mul z z))))
    rw [IntCast.castZ_add E a, IntCast.castZ_add E d, IntCast.castZ_add E b, HasseDavenport.castZ_neg E c]
    symm
    calc (E.add (E.add (E.add (castZ E a) (E.mul (castZ E b) (E.mul z z))) (E.mul (castZ E c) (E.mul (E.mul z z) (E.mul z z)))) (E.mul (castZ E d) (E.mul (E.mul (E.mul z z) (E.mul z z)) (E.mul z z)))) = E.add (E.add (E.add (E.add (E.add (castZ E a) (E.neg (castZ E c))) (E.mul (E.add (castZ E d) (E.neg (castZ E c))) z)) (E.mul (E.add (castZ E b) (E.neg (castZ E c))) (E.mul z z))) (E.mul (E.neg (castZ E c)) (E.mul (E.mul z z) z))) (E.mul (E.add (castZ E c) (E.mul (castZ E d) (E.mul z (E.add z (E.neg E.one))))) (E.add (E.add (E.add (E.add E.one z) (E.mul z z)) (E.mul (E.mul z z) z)) (E.mul (E.mul (E.mul z z) z) z))) := by lib_ring
      _ = E.add (E.add (E.add (E.add (E.add (castZ E a) (E.neg (castZ E c))) (E.mul (E.add (castZ E d) (E.neg (castZ E c))) z)) (E.mul (E.add (castZ E b) (E.neg (castZ E c))) (E.mul z z))) (E.mul (E.neg (castZ E c)) (E.mul (E.mul z z) z))) (E.mul (E.add (castZ E c) (E.mul (castZ E d) (E.mul z (E.add z (E.neg E.one))))) E.zero) := by rw [hz']
      _ = (E.add (E.add (E.add (E.add (castZ E a) (E.neg (castZ E c))) (E.mul (E.add (castZ E d) (E.neg (castZ E c))) z)) (E.mul (E.add (castZ E b) (E.neg (castZ E c))) (E.mul z z))) (E.mul (E.neg (castZ E c)) (E.mul (E.mul z z) z))) := by lib_ring

/-- Φ_5(z²) = 0. -/
theorem phi2 (z : S) (hz : Phi E z) : Phi E (E.mul z z) := by
  have hz' : (E.add (E.add (E.add (E.add E.one z) (E.mul z z)) (E.mul (E.mul z z) z)) (E.mul (E.mul (E.mul z z) z) z)) = E.zero := hz
  show E.add (E.add (E.add (E.add E.one (E.mul z z)) (E.mul (E.mul z z) (E.mul z z))) (E.mul (E.mul (E.mul z z) (E.mul z z)) (E.mul z z)))
    (E.mul (E.mul (E.mul (E.mul z z) (E.mul z z)) (E.mul z z)) (E.mul z z)) = E.zero
  calc _ = E.mul (E.add (E.add (E.add (E.add E.one (E.neg z)) (E.mul z z)) (E.neg (E.mul (E.mul z z) z))) (E.mul (E.mul (E.mul z z) z) z)) (E.add (E.add (E.add (E.add E.one z) (E.mul z z)) (E.mul (E.mul z z) z)) (E.mul (E.mul (E.mul z z) z) z)) := by lib_ring
    _ = E.zero := by rw [hz']; lib_ring

/-- **φ_z(σ(3) lift x) = φ_z(lift σ₂x)** (σ(3) = σ₂ since 2·3 = 1 in 𝔽_5). -/
theorem phz_gsig_sg2 (z : S) (hz : Phi E z) (x : Int × Int × Int × Int) :
    CycEis.phz E 4 z (CycGal.gsig LibInt.intR 4 (mk 4 3) (lift x)) = CycEis.phz E 4 z (lift (Euc5Norm.sg2 x)) := by
  have h2 : pw E z (mk 4 2).val = E.mul z z := by
    show E.mul (E.mul E.one z) z = E.mul z z
    lib_ring
  rw [CycGalEv.phz_gsig E 4 z (z5 E z hz) (mk 4 2) (mk 4 3) rfl (lift x), h2,
    phz_lift E (E.mul z z) (phi2 E z hz), phz_lift E z hz, ev_sg2 E z hz]

/-- **φ_z(σ(2) lift x) = φ_z(lift σ₃x)** (σ(2) = σ₃ since 3·2 = 1 in 𝔽_5; z⁸ = z³). -/
theorem phz_gsig_sg3 (z : S) (hz : Phi E z) : ∀ x : Int × Int × Int × Int,
    CycEis.phz E 4 z (CycGal.gsig LibInt.intR 4 (mk 4 2) (lift x)) = CycEis.phz E 4 z (lift (Euc5Norm.sg3 x))
  | (a, b, c, d) => by
    have h3 : pw E z (mk 4 3).val = E.mul (pw E z 4) (pw E z 4) := by
      rw [← SymG.pw_add E z 4 4]
      show pw E z 3 = pw E z (3 + 5)
      rw [SymG.pw_add E z 3 5, z5 E z hz]
      lib_ring
    rw [CycGalEv.phz_gsig E 4 z (z5 E z hz) (mk 4 3) (mk 4 2) rfl (lift (a, b, c, d)), h3,
      phz_lift E _ (phi2 E _ (Euc5Cj.phi4 E z hz)), phz_lift E z hz,
      show Euc5Norm.sg3 (a, b, c, d) = Euc5Cj.cj (Euc5Norm.sg2 (a, b, c, d)) from rfl,
      Euc5Cj.ev_cj E z hz, ev_sg2 E (pw E z 4) (Euc5Cj.phi4 E z hz)]

end Euc5Sg2Ev

#print axioms Euc5Sg2Ev.ev_sg2
#print axioms Euc5Sg2Ev.phi2
#print axioms Euc5Sg2Ev.phz_gsig_sg2
#print axioms Euc5Sg2Ev.phz_gsig_sg3

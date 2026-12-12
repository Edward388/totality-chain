/-
  lang/Euc5Sq — T49 (ℓ = 5, symbols step 9, u4 part): **x² real ⇒ the computed symbols of x add up to 0**.
  With Y = φ_u(x)^M: Y² = φ_u(x²)^M (lang/Euc5Ev.phz_lift_mul), so G(Y)² = G(φ_u(x²)^M) = 1 (lang/RealSym,
  lang/Euc5Cj.real_hre); also G(Y)⁵ = G(Y⁵) = 1, hence G(Y) = 1 and ρ(u)^(Σ s_i) = 1. This covers x with
  cj x = ±x, e.g. primes of residue degree 2 and 4 above p ≢ 1 (mod 5).
    phz_sq, G_one_of_sq, rho_sq5
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Euc5Cj
import lib.RingTac

namespace Euc5Sq

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open Euc5Ev Euc5Cj

variable {R : Type} (K : CRing R)

theorem phz_sq (x : Int × Int × Int × Int) (M : Nat) :
    pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4) (lift ((Cyclo5.cyc5 LibInt.intR).mul x x))) M
      = (CycRing.cyc K 4).mul (pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4) (lift x)) M)
          (pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4) (lift x)) M) := by
  rw [← phz_lift_mul (CycRing.cyc K 4) (CycUnit.u K 4) (phi_u K) x x,
    CycEis.phz_mul (CycRing.cyc K 4) 4 (CycUnit.u K 4) (CycUnit.u_ell K 4), Frobenius.pw_mul]

/-- X² = 1 and X⁵ = 1 ⇒ X = 1. -/
theorem one_of_sq {S : Type} (E : CRing S) (X : S) (h2 : E.mul X X = E.one) (h5 : pw E X 5 = E.one) : X = E.one := by
  rw [show (5 : Nat) = 2 + 2 + 1 from rfl, RealSym.sq_odd, h2, RealSym.one_pw] at h5
  calc X = E.mul E.one X := by lib_ring
    _ = E.one := h5

theorem rho_sq5 (g : Zp 4) (hg : OrdMul.Ord (ring 4) g 4)
    {T : Type} (F : CRing T) (ρ : CycRing.C K 4 → T)
    (hmul : ∀ x y, ρ ((CycRing.cyc K 4).mul x y) = F.mul (ρ x) (ρ y)) (hone : ρ (CycRing.cyc K 4).one = F.one)
    (hK : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T) (hu1 : ρ (CycUnit.u K 4) ≠ F.one)
    (x : Int × Int × Int × Int) (hx : cj ((Cyclo5.cyc5 LibInt.intR).mul x x) = (Cyclo5.cyc5 LibInt.intR).mul x x) (M : Nat)
    (hY : pw (CycRing.cyc K 4) (pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4) (lift x)) M) 5
      = (CycRing.cyc K 4).one) :
    pw F (ρ (CycUnit.u K 4))
        (SymRho.sumN (EisRhoF.syF K 3 g F ρ dec
          (pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4) (lift x)) M)) 4)
      = F.one := by
  have hY2 : pw (CycRing.cyc K 4) (pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4)
      (lift ((Cyclo5.cyc5 LibInt.intR).mul x x))) M) 5 = (CycRing.cyc K 4).one := by
    rw [phz_sq, Frobenius.pw_mul, hY]
    lib_ring
  have hG2 := RealSym.G_real_v K 3 g hg CubicFive.five_prime 1 rfl _ M hY2 (real_hre K _ hx)
  rw [phz_sq, SymG.G_mul K 3 g hg.1] at hG2
  have hG5 : pw (CycRing.cyc K 4) (SymG.G K 3 g (pw (CycRing.cyc K 4) (CycEis.phz (CycRing.cyc K 4) 4 (CycUnit.u K 4) (lift x)) M)) 5
      = (CycRing.cyc K 4).one := by
    rw [← SymB1.G_pw K 3 g hg _ 5, hY]
    exact SymB1.G_one K 3 g hg
  rw [← EisRhoF.rho_G_field K 3 g hg.1 F ρ hmul hone hK h10 dec CubicFive.five_prime hu1 _ hY,
    one_of_sq _ _ hG2 hG5, hone]

end Euc5Sq

#print axioms Euc5Sq.phz_sq
#print axioms Euc5Sq.one_of_sq
#print axioms Euc5Sq.rho_sq5

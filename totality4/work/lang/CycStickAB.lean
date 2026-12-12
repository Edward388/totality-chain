/-
  lang/CycStickAB — T49/T53 (general ℓ = k + 2): **Stickelberger for every factor J(χ^a, χ^b) of A ∈ ℤ[C_ℓ]** at the prime
  P_1 (σ ↦ g^n, p − 1 = ℓn); the other primes P_t are its Galois conjugates (CycGalEv, CycGalA):
    psp_red      ι(χ(x)^a) = x^(an)
    jac_red_ab   ι(J(χ^a, χ^b)) = Σ_x x^(an) (1 − x)^(bn)
    cyc_ab_lt    a + b + 1 ≤ ℓ, 1 ≤ a ⇒ ι(J(χ^a, χ^b)) = 0           (P_1 | J(χ^a, χ^b))
    cyc_ab_ge    ℓ = a + κ, b = κ + μ ≤ ℓ − 1 ⇒ ι(J(χ^a, χ^b)) ≠ 0     (P_1 ∤ J(χ^a, χ^b) when a + b ≥ ℓ)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycStick

namespace CycStickAB

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hpr hg in
theorem psp_red (k n a : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n) (x : Zp (j + 1 + 1)) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a x) = pw (ring (j + 1 + 1)) x (a * n) := by
  have hz := CycStick.z_ell j g hg k n 1 hN
  show CycEis.phz (ring (j + 1 + 1)) (k + 1) _ (pw (gring LibInt.intR (k + 1)) (CycPrim.chi (k + 1) j g x) a) = _
  rw [JprHom.map_pw (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ (CycEis.phz_mul (ring (j + 1 + 1)) (k + 1) _ hz)
      (CycEis.phz_one (ring (j + 1 + 1)) (k + 1) _),
    CycEis.phz_chi (ring (j + 1 + 1)) j g hpr hg (k + 1) _ hz x,
    CycStick.psi_red j g hpr hg n 1 (Nat.le_trans hn (Nat.le_of_eq (by lib_nat))) x, TwoPower.pwpow,
    show 1 * n * a = a * n by lib_nat]

include hpr hg in
theorem jac_red_ab (k n a b : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a)
          (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) b)) =
      sumK (ring (j + 1 + 1)) (fun x => (ring (j + 1 + 1)).mul (pw (ring (j + 1 + 1)) x (a * n))
        (pw (ring (j + 1 + 1)) ((ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one) (b * n)))
        (CMInert.allZ (j + 1 + 1) (j + 1 + 1 + 1)) := by
  have hz := CycStick.z_ell j g hg k n 1 hN
  rw [JprHom.j2_map (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ j
    (CycEis.phz_add (ring (j + 1 + 1)) (k + 1) _) (CycEis.phz_zero (ring (j + 1 + 1)) (k + 1) _)
    (CycEis.phz_mul (ring (j + 1 + 1)) (k + 1) _ hz)]
  exact sumK_ext (ring (j + 1 + 1)) _ _ (fun x => by
    show (ring (j + 1 + 1)).mul
        (CycEis.phz (ring (j + 1 + 1)) (k + 1) _ (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a x))
        (CycEis.phz (ring (j + 1 + 1)) (k + 1) _ (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) b
          ((ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg x)))) = _
    rw [psp_red j g hpr hg k n a hN hn, psp_red j g hpr hg k n b hN hn,
      show (ring (j + 1 + 1)).add (ring (j + 1 + 1)).one ((ring (j + 1 + 1)).neg x) =
        (ring (j + 1 + 1)).add ((ring (j + 1 + 1)).neg x) (ring (j + 1 + 1)).one by lib_ring]) _

include hpr hg in
/-- **P_1 | J(χ^a, χ^b)** when a + b < ℓ. -/
theorem cyc_ab_lt (k n a b : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hab : a + b + 1 ≤ k + 2) (h1 : 1 ≤ a) (hn : 1 ≤ n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a)
          (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) b)) = (ring (j + 1 + 1)).zero := by
  rw [jac_red_ab j g hpr hg k n a b hN hn]
  exact StickL.stick_ab_lt (j + 1) hpr (k + 2) n a b hN hab h1 hn

include hpr hg in
/-- **P_1 ∤ J(χ^a, χ^(κ+μ))** when ℓ = a + κ and κ + μ < ℓ. -/
theorem cyc_ab_ge (k n a κ μ : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hℓ : k + 2 = a + κ) (h1 : 1 ≤ a) (hβ : κ + μ + 1 ≤ a + κ)
    (hn : 1 ≤ n) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) a)
          (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (κ + μ))) ≠ (ring (j + 1 + 1)).zero := by
  intro h0
  rw [jac_red_ab j g hpr hg k n a (κ + μ) hN hn] at h0
  exact StickL.stick_ab_ge (j + 1) hpr a κ μ n (hN.trans (congrArg (· * n) hℓ)) h1 hβ hn h0

end CycStickAB

#print axioms CycStickAB.psp_red
#print axioms CycStickAB.jac_red_ab
#print axioms CycStickAB.cyc_ab_lt
#print axioms CycStickAB.cyc_ab_ge

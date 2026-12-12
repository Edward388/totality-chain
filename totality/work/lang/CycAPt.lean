/-
  lang/CycAPt — T49/T53 (general ℓ = k + 2): **the primary element A ∈ ℤ[C_ℓ] lies in the conjugate primes P_c**.
  ι_z = φ_z with z = (g^n)^1 (P_1), c = (c' + 1)·1 with c·d = 1, and an index i with (c' + 1)(i + 1) = 1 + ℓq, i + 1 ≤ k:
    psp_psp      (χ^a)^b = χ^(ab)
    fac_zero     ι_z J((χ^c)^(i+1), χ^c) = 0      (the factor J(χ, χ^c), 1 + c < ℓ, CycStickAB)
    cyc_A_Pc     ι_(z^c)(A(χ)) = 0                (CycGalA: ι_z(A(χ^c)) = ι_(z^c)(A(χ)); JprZero)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycGalA
import lang.CycStickAB
import lang.CycPsp
import lang.JprZero

namespace CycAPt

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

theorem psp_psp (m j : Nat) (g : Zp (j + 1 + 1)) (a b : Nat) (x : Zp (j + 1 + 1)) :
    psp (gring LibInt.intR m) j (psp (gring LibInt.intR m) j (CycPrim.chi m j g) a) b x =
      psp (gring LibInt.intR m) j (CycPrim.chi m j g) (a * b) x :=
  TwoPower.pwpow (gring LibInt.intR m) (CycPrim.chi m j g x) a b

variable (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hpr hg in
/-- **the factor J(χ, χ^c) of A(χ^c) lies in P_1**. -/
theorem fac_zero (k n c' i q : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n) (hc : c' + 1 + 1 + 1 ≤ k + 2)
    (hi : (c' + 1) * (i + 1) = 0 + 1 + (k + 1 + 1) * q) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (J2 (gring LibInt.intR (k + 1)) j
          (psp (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (c' + 1)) (i + 1))
          (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (c' + 1))) = (ring (j + 1 + 1)).zero := by
  have e : J2 (gring LibInt.intR (k + 1)) j
      (psp (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (c' + 1)) (i + 1))
      (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (c' + 1)) =
    J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) 1)
      (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (c' + 1)) :=
    EisBridge.j2_congr _ j _ _ _ _ (fun x => by
      rw [psp_psp, hi, CycPsp.psp_ell (k + 1) j g 0 q x]) (fun _ => rfl)
  rw [e]
  exact CycStickAB.cyc_ab_lt j g hpr hg k n 1 (c' + 1) hN (by
    show 1 + (c' + 1) + 1 ≤ k + 2
    exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) hc) (Nat.le_refl 1) hn

include hpr hg in
/-- **A(χ) ∈ P_c**: ι_(z^c)(A(χ)) = 0. -/
theorem cyc_A_Pc (k n c' i q : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n) (hc : c' + 1 + 1 + 1 ≤ k + 2)
    (hi : (c' + 1) * (i + 1) = 0 + 1 + (k + 1 + 1) * q) (hik : i + 1 ≤ k)
    (c d : Zp (k + 1)) (hcd : (ring (k + 1)).mul c d = (ring (k + 1)).one) (hcc : c = nsm (ring (k + 1)) (c' + 1) (ring (k + 1)).one) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1) c.val)
        (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k) = (ring (j + 1 + 1)).zero := by
  have hz := CycStick.z_ell j g hg k n 1 hN
  rw [← CycGalA.phz_AA (k + 1) j g c d hcd (ring (j + 1 + 1)) _ hz c' hcc k]
  have hmul := CycEis.phz_mul (ring (j + 1 + 1)) (k + 1) _ hz
  have hone := CycEis.phz_one (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
  have hadd := CycEis.phz_add (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
  have hzero := CycEis.phz_zero (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
  rw [EisBridge.aa_map (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ hadd hzero hmul hone j
    (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (c' + 1)) _ (fun _ => rfl) k]
  show (ring (j + 1 + 1)).mul (jpr (ring (j + 1 + 1)) j _ k) _ = _
  rw [JprZero.jpr_zero (ring (j + 1 + 1)) j _ i _ k hik]
  · show (ring (j + 1 + 1)).mul (ring (j + 1 + 1)).zero _ = _
    lib_ring
  · rw [← fac_zero j g hpr hg k n c' i q hN hn hc hi, JprHom.j2_map (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ j hadd hzero hmul]
    exact EisBridge.j2_congr _ j _ _ _ _
      (fun x => (JprHom.map_pw (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ hmul hone _ (i + 1)).symm) (fun _ => rfl)

end CycAPt

#print axioms CycAPt.psp_psp
#print axioms CycAPt.fac_zero
#print axioms CycAPt.cyc_A_Pc

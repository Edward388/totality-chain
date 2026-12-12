/-
  lang/CycAPneg — T49/T53 (prime ℓ = k + 2): **the primary element A ∉ P_(ℓ−1)**, the complement of CycAPall
  (G(χ)^ℓ = p·A, so A has valuation 0 at the prime where G^ℓ has valuation 1).
  At P_1 (z = (g^n)^1) every factor J(χ^(−(i+1)), χ^(−1)) of A(χ^(−1)) = A(χ^(k+1)) has exponents (k + 1 − i) + (k + 1) ≥ ℓ,
  so it does not vanish (CycStickAB.cyc_ab_ge); 𝔽_p has no zero divisors, so neither does the product.
    jpr_ne       nonvanishing factors ⇒ nonvanishing Jacobi product (no zero divisors)
    fac_ne       ι J((χ^(k+1))^(i+1), χ^(k+1)) ≠ 0       (k = i + 1 + r)
    cyc_A_Pneg   ι_(z^(ℓ−1))(A(χ)) ≠ 0
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.CycAPt

namespace CycAPneg

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen
open FiniteRecChain (ite_pos' ite_neg')

theorem le_exists : ∀ {a b : Nat}, a ≤ b → ∃ r, b = a + r
  | _, _, Nat.le.refl => ⟨0, rfl⟩
  | _, _, Nat.le.step h => match le_exists h with
    | ⟨r, hr⟩ => ⟨r + 1, congrArg Nat.succ hr⟩

/-- **a Jacobi product with nonvanishing factors is nonzero** in a ring without zero divisors. -/
theorem jpr_ne {S : Type} (E : CRing S) (hE : NoZD E) (h1 : E.one ≠ E.zero) (j : Nat) (ψ : Zp (j + 1 + 1) → S) :
    ∀ k, (∀ i, i + 1 ≤ k → J2 E j (psp E j ψ (i + 1)) ψ ≠ E.zero) → jpr E j ψ k ≠ E.zero
  | 0, _ => h1
  | k + 1, h => fun h0 => by
    cases hE _ _ h0 with
    | inl e => exact jpr_ne E hE h1 j ψ k (fun i hi => h i (Nat.le_trans hi (Nat.le_succ k))) e
    | inr e => exact h k (Nat.le_refl _) e

variable (j : Nat) (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hpr hg in
/-- **the factors of A(χ^(−1)) do not lie in P_1**. -/
theorem fac_ne (k n i r : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n) (hk : k = i + 1 + r) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (J2 (gring LibInt.intR (k + 1)) j
          (psp (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (k + 1)) (i + 1))
          (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (k + 1))) ≠ (ring (j + 1 + 1)).zero := by
  have e : J2 (gring LibInt.intR (k + 1)) j
      (psp (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (k + 1)) (i + 1))
      (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (k + 1)) =
    J2 (gring LibInt.intR (k + 1)) j (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (r + 1 + 1))
      (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) ((i + 1) + (r + 1))) :=
    EisBridge.j2_congr _ j _ _ _ _
      (fun x => by
        rw [CycAPt.psp_psp, show (k + 1) * (i + 1) = (r + 1) + 1 + (k + 1 + 1) * i by rw [hk]; lib_nat,
          CycPsp.psp_ell (k + 1) j g (r + 1) i x])
      (fun x => by rw [show (i + 1) + (r + 1) = k + 1 by rw [hk]; lib_nat])
  rw [e]
  exact CycStickAB.cyc_ab_ge j g hpr hg k n (r + 1 + 1) (i + 1) (r + 1) hN (by rw [hk]; lib_nat)
    (Nat.le_add_left 1 (r + 1)) (Nat.le_of_eq (by lib_nat)) hn

include hpr hg in
/-- **A ∉ P_(ℓ−1)**: ι_(z^(ℓ−1))(A(χ)) ≠ 0. -/
theorem cyc_A_Pneg (k n : Nat) (hN : j + 1 + 1 = (k + 2) * n) (hn : 1 ≤ n)
    (c d : Zp (k + 1)) (hcd : (ring (k + 1)).mul c d = (ring (k + 1)).one) (hcc : c = nsm (ring (k + 1)) (k + 1) (ring (k + 1)).one) :
    CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1) c.val)
        (EisBridge.AA (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) k) ≠ (ring (j + 1 + 1)).zero := by
  have hz := CycStick.z_ell j g hg k n 1 hN
  rw [← CycGalA.phz_AA (k + 1) j g c d hcd (ring (j + 1 + 1)) _ hz k hcc k]
  have hmul := CycEis.phz_mul (ring (j + 1 + 1)) (k + 1) _ hz
  have hone := CycEis.phz_one (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
  have hadd := CycEis.phz_add (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
  have hzero := CycEis.phz_zero (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
  have hE := ZMod.nozd (j + 1) hpr
  have h1 := PowerSum.one_ne_zero' (j + 1)
  rw [EisBridge.aa_map (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ hadd hzero hmul hone j
    (psp (gring LibInt.intR (k + 1)) j (CycPrim.chi (k + 1) j g) (k + 1)) _ (fun _ => rfl) k]
  intro h0
  cases hE _ _ h0 with
  | inl hj =>
    refine jpr_ne (ring (j + 1 + 1)) hE h1 j _ k (fun i hi => ?_) hj
    obtain ⟨r, hr⟩ := le_exists hi
    intro hf
    apply fac_ne j g hpr hg k n i r hN hn hr
    rw [JprHom.j2_map (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ j hadd hzero hmul]
    refine (EisBridge.j2_congr _ j _ _ _ _
      (fun x => JprHom.map_pw (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ hmul hone _ (i + 1)) (fun _ => rfl)).trans hf
  | inr hc =>
    have hy : iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ≠ (ring (j + 1 + 1)).zero := fun h => by
      have := CharSumGen.iv_mul j hpr _ (PrimA.neg_one_ne j)
      rw [h] at this
      exact h1 (this.symm.trans (by lib_ring))
    have hpsi : CycChar.psi (j + 1) g (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)) ≠ (ring (j + 1 + 1)).zero := by
      rw [CycStick.psi_red j g hpr hg n 1 (Nat.le_trans hn (Nat.le_of_eq (by lib_nat)))]
      exact DLog.pw_ne_zero (j + 1) hpr _ hy _
    have hc' : CycEis.phz (ring (j + 1 + 1)) (k + 1) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g n) 1)
        (pw (gring LibInt.intR (k + 1)) (CycPrim.chi (k + 1) j g (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))) (k + 1)) =
        (ring (j + 1 + 1)).zero := hc
    rw [JprHom.map_pw (gring LibInt.intR (k + 1)) (ring (j + 1 + 1)) _ hmul hone,
      CycEis.phz_chi (ring (j + 1 + 1)) j g hpr hg (k + 1) _ hz] at hc'
    exact DLog.pw_ne_zero (j + 1) hpr _ hpsi (k + 1) hc'

end CycAPneg

#print axioms CycAPneg.jpr_ne
#print axioms CycAPneg.fac_ne
#print axioms CycAPneg.cyc_A_Pneg

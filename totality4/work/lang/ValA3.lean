/-
  lang/ValA3 — T49/T54 (step 8): **the primary element A ∈ ℤ[C_ℓ] has P_1-valuation exactly ℓ − 2**:
  under ι_N = φ_z : ℤ[C_ℓ] → ℤ/p^N (z = ψ_(N,n)(g), the prime P_1), with ℓ = kk + 2,
    jpr_val      ι_N ∏_(i ≤ m) J(χ^i, χ) = P^m·U, red U ≠ 0     (m ≤ ℓ − 2; ValA2.fac_val, ValP.val_mul)
    A_val        ι_N(A) = P^(ℓ−2)·U, red U ≠ 0                    (χ(−1) maps to a unit)
  With N > ℓ − 2 this is v_(P_1)(A) = ℓ − 2, i.e. v_(P_1)(G(χ)^ℓ) = ℓ − 1 — the Stickelberger exponent at P_1.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ValA2

namespace ValA3

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob CharSumGen

variable (j M k J₂ k₂ N'' : Nat) (hk : M + 1 = (j + 1 + 1 + 1) * k) (hk₂ : M + 1 = (J₂ + 1 + 1) * k₂)
  (hM₂ : J₂ + 1 + 1 = (j + 1 + 1 + 1) * (j + 1 + 1 + 1))
  (hN0 : pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) (N'' + 1 + 1) = (ring M).zero)
  (g : Zp (j + 1 + 1)) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
  (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))

include hk hk₂ hM₂ hN0 hpr hg in
/-- **ι_N ∏_(i ≤ m) J(χ^i, χ) = P^m·U**. -/
theorem jpr_val (kk n e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * n) (he : e + 1 = n) (hn : 1 ≤ n) :
    ∀ m, m ≤ kk → ∃ U, CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) m) =
        (ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) m) U ∧
      RedP2.red (j + 1) M U ≠ (ring (j + 1 + 1)).zero
  | 0, _ => ⟨(ring M).one, by
      show CycEis.phz (ring M) (kk + 1) _ (gring LibInt.intR (kk + 1)).one = (ring M).mul (ring M).one (ring M).one
      rw [CycEis.phz_one]; lib_ring,
      by rw [RedP2.red_one (j + 1) M k hk]; exact PowerSum.one_ne_zero' (j + 1)⟩
  | m + 1, h => by
    have hz := ValA1.z_ellN j M k (N'' + 1) hk hN0 g hg kk n e hN he
    obtain ⟨U, hU, hU0⟩ := jpr_val kk n e hN he hn m (Nat.le_trans (Nat.le_succ m) h)
    obtain ⟨u, hu, hu0⟩ := ValA2.fac_val j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 g hpr hg kk n e m hN he hn h
    obtain ⟨hprod, hred⟩ := ValP.val_mul (j + 1) M k hk hpr m 1 U u hU0 hu0
    refine ⟨(ring M).mul U u, ?_, hred⟩
    show CycEis.phz (ring M) (kk + 1) _ ((gring LibInt.intR (kk + 1)).mul (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) m)
      (J2 (gring LibInt.intR (kk + 1)) j (psp (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) (m + 1)) (CycPrim.chi (kk + 1) j g))) = _
    rw [CycEis.phz_mul (ring M) (kk + 1) _ hz, hU, hu, ← hprod]
    show _ = (ring M).mul ((ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) m) U)
      ((ring M).mul ((ring M).mul (ring M).one (nsm (ring M) (j + 1 + 1 + 1) (ring M).one)) u)
    lib_ring

include hk hk₂ hM₂ hN0 hpr hg in
/-- **ι_N(A) = P^(ℓ−2)·U with U a unit modulo p**: v_(P_1)(A) = ℓ − 2. -/
theorem A_val (kk n e : Nat) (hN : j + 1 + 1 = (kk + 1 + 1) * n) (he : e + 1 = n) (hn : 1 ≤ n) :
    ∃ U, CycEis.phz (ring M) (kk + 1) (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) g)
        (EisBridge.AA (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) kk) =
        (ring M).mul (pw (ring M) (nsm (ring M) (j + 1 + 1 + 1) (ring M).one) kk) U ∧
      RedP2.red (j + 1) M U ≠ (ring (j + 1 + 1)).zero := by
  have hz := ValA1.z_ellN j M k (N'' + 1) hk hN0 g hg kk n e hN he
  obtain ⟨U, hU, hU0⟩ := jpr_val j M k J₂ k₂ N'' hk hk₂ hM₂ hN0 g hpr hg kk n e hN he hn kk (Nat.le_refl kk)
  have hy : iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one) ≠ (ring (j + 1 + 1)).zero := fun h => by
    have := CharSumGen.iv_mul j hpr _ (PrimA.neg_one_ne j)
    rw [h] at this
    exact PowerSum.one_ne_zero' (j + 1) (this.symm.trans (by lib_ring))
  have hw : RedP2.red (j + 1) M (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))
      ≠ (ring (j + 1 + 1)).zero := by
    rw [TeichN.red_psiN (j + 1) M k hk hpr]
    exact DLog.pw_ne_zero (j + 1) hpr _ hy _
  refine ⟨(ring M).mul U (TeichN.psiN (j + 1) M (N'' + 1) (e + 1) (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one))), ?_, ?_⟩
  · show CycEis.phz (ring M) (kk + 1) _ ((gring LibInt.intR (kk + 1)).mul (jpr (gring LibInt.intR (kk + 1)) j (CycPrim.chi (kk + 1) j g) kk)
      (CycPrim.chi (kk + 1) j g (iv j ((ring (j + 1 + 1)).neg (ring (j + 1 + 1)).one)))) = _
    rw [CycEis.phz_mul (ring M) (kk + 1) _ hz, hU, ValA1.phz_chiN j M k (N'' + 1) hk hN0 g hpr hg kk e hz]
    lib_ring
  · intro h0
    rw [RedP2.red_mul (j + 1) M k hk] at h0
    cases ZMod.nozd (j + 1) hpr _ _ h0 with
    | inl h => exact hU0 h
    | inr h => exact hw h

end ValA3

#print axioms ValA3.jpr_val
#print axioms ValA3.A_val

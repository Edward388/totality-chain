/-
  lang/EisAlphaP — T49 (general ℓ ≥ 5): **Eisenstein's reciprocity for a primary prime element α of norm p**.
  For α primary (α ≡ rational integer mod (1 − ζ)², i.e. Σ_i i·α(i) ≡ 0 mod ℓ), the root of unity in A ≡ ±σ^(j₀)B is ±1
  (lang/PrimAlpha2), so the relation of lang/EisAlpha becomes
    G(φ_u(α)^M) = (u^T)^(ℓ−1),   T = Σ_c k_c (ℓ − 1 − c)        in E = 𝔽_q[C_ℓ]/(N),
  where u^(k_c) is the symbol of q^(−e) at P_c and G is the global-symbol operator (lang/SymG).
    eis_alpha_of     the relation of EisAlpha for a given congruence A ≡ ε σ^(j₀) B (mod N)
    eis_alpha_prim   the primary case: j₀ = 0
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.EisAlpha
import lang.PrimAlpha2
import lib.RingTac
import lib.Semi

namespace EisAlphaP

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)
open EisAlpha

/-- **the reciprocity relation from a given congruence A ≡ ε σ^(j₀) B (mod N)**. -/
theorem eis_alpha_of (j ms t h' : Nat)
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1))
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (M' : Nat) (hM' : M = M' + M') (jj : Zp (ms + 1 + 1 + 1)) (ε : Int) (hε : ε = 1 ∨ ε = -1)
    (hmod : ModN.ModN (ms + 1 + 1 + 1) (StickElem.A j g (ms + 1))
      (gmul LibInt.intR (ms + 1 + 1 + 1) (mono LibInt.intR (ms + 1 + 1 + 1) jj ε) (StickElem.B (ms + 1) h' α))) :
      (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).mul
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) (jj.val * M)) (ms + 1 + 1 + 1))
          (SymG.G (ring (k' + 1)) (ms + 1 + 1) gl
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
              (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
        = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (SymProdW.T k (EisRecV.vS (ms + 1 + 1)) (ms + 1 + 1 + 1))) (ms + 1 + 1 + 1) := by
  have hU := unit_alpha k' hq (ms + 1 + 1) (j + 1 + 1 + 1) hℓ hp α iv h' hNα
  have hA := EisRecA.eis_recip_A j g hpr hg (ms + 1) t hℓ hN k' hq e hQ M hqn hp s hs k (EisRecV.vS (ms + 1 + 1)) hk
    (EisRecV.vS_spec (ms + 1 + 1))
  have hA' : pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
        (StickElem.A j g (ms + 1))) M
      = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
          (SymProdW.T k (EisRecV.vS (ms + 1 + 1)) (ms + 1 + 1 + 1)) := hA
  have hAB := PhzModN.phz_A_B (ring (k' + 1)) (ms + 1 + 1) hℓ _ _ jj ε hmod
  -- Y^ℓ = 1
  have hcd : (ring (ms + 1 + 1 + 1)).mul (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
      (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
      = (ring (ms + 1 + 1 + 1)).one := by
    have hf := NthEis.fermat_unit (ms + 1 + 1) hℓ _ hc0
    have h2 : (ring (ms + 1 + 1 + 1)).mul (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
        (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
        = pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1 + 1) := by
      show _ = (ring (ms + 1 + 1 + 1)).mul (pw (ring (ms + 1 + 1 + 1)) (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one) (ms + 1 + 1))
        (nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one)
      lib_ring
    exact h2.trans hf
  have hY := SymY.Y_ell (ms + 1 + 1 + 1) k' hq _ _ hcd rfl e (q_order (ms + 1 + 1) (k' + 1 + 1) e M hqn) M hqn _ hU
  -- the three factors
  have hC1 : SymG.G (ring (k' + 1)) (ms + 1 + 1) gl (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (castZ (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) ε) M) = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one := by
    rw [hM']
    exact G_eps (ring (k' + 1)) (ms + 1 + 1) gl hgl ε hε M'
  have hU1 : SymG.G (ring (k' + 1)) (ms + 1 + 1) gl (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) jj.val) M)
      = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) (jj.val * M)) (ms + 1 + 1 + 1) := by
    rw [TwoPower.pwpow]
    exact SymG.G_u (ring (k' + 1)) (ms + 1 + 1) gl hgl.1 (jj.val * M)
  have hB1 := G_Bsym (ring (k' + 1)) (ms + 1 + 1) gl hgl hℓ (h' + 1) hh α M hY
  have hGA : SymG.G (ring (k' + 1)) (ms + 1 + 1) gl (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
        (StickElem.A j g (ms + 1))) M)
      = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
            (SymProdW.T k (EisRecV.vS (ms + 1 + 1)) (ms + 1 + 1 + 1))) (ms + 1 + 1 + 1) := by
    rw [hA']
    exact SymG.G_u (ring (k' + 1)) (ms + 1 + 1) gl hgl.1 _
  rw [hAB, Frobenius.pw_mul, Frobenius.pw_mul, SymG.G_mul (ring (k' + 1)) (ms + 1 + 1) gl hgl.1,
    SymG.G_mul (ring (k' + 1)) (ms + 1 + 1) gl hgl.1, hC1, hU1] at hGA
  have hB2 : SymG.G (ring (k' + 1)) (ms + 1 + 1) gl (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
      (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
        (StickElem.B (ms + 1) h' α)) M)
      = SymG.G (ring (k' + 1)) (ms + 1 + 1) gl (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M) := hB1
  rw [hB2] at hGA
  rw [← hGA]
  lib_ring

/-- **Eisenstein's reciprocity for a primary prime element α of norm p (global-symbol form)**:
G(φ_u(α)^M) = (u^T)^(ℓ−1) in E = 𝔽_q[C_ℓ]/(N), T = Σ_c k_c(ℓ−1−c). -/
theorem eis_alpha_prim (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1))
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (h0 : RedP2.red (j + 1) Mp (ConjUnit.Y Mp (ms + 1 + 1 + 1) (TeichN.psiN (j + 1) Mp (ms + 1) (t + 1) g) α
        (ring (ms + 1 + 1 + 1)).one) = (ring (j + 1 + 1)).zero)
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (M' : Nat) (hM' : M = M' + M') (hprim : PrimAlpha1.Prim (ms + 1 + 1) α) (h2 : Nat) (ht : t + 1 = 2 * h2) :
          (SymG.G (ring (k' + 1)) (ms + 1 + 1) gl
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
              (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
        = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (SymProdW.T k (EisRecV.vS (ms + 1 + 1)) (ms + 1 + 1 + 1))) (ms + 1 + 1 + 1) := by
  obtain ⟨jj, ε, hε, hmod⟩ := StickInst.stick_inst j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0
  have hrel := eis_alpha_of j ms t h' hpr g hg hℓ hN hh α iv hNα k' hq e hQ M hqn hp s hs k hk gl hgl hc0 M' hM' jj ε hε hmod
  have hN2 : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (2 * h2) := by rw [hN, ht]
  have hk2 : ms + 1 + 1 = 2 * h' + 1 :=
    Nat.succ.inj (hh.trans (show h' + 1 + (h' + 1) = 2 * h' + 1 + 1 by lib_nat))
  have hA := PrimAlpha2.A_val (ms + 1 + 1) j g hpr hg h2 hN2 (ms + 1 + 1) h' hk2
  have hB : (CycEis.phz (PrimAlpha1.D (ms + 1 + 1)) (ms + 1 + 1 + 1) (PrimAlpha1.z (ms + 1 + 1))
      (AbsPair.Bp (gring LibInt.intR (ms + 1 + 1 + 1)) (StickBB.ents (ms + 1 + 1 + 1) α (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))).2
      = (ring (ms + 1 + 1 + 1)).zero := by
    rw [PhzPw.phz_Bp (PrimAlpha1.D (ms + 1 + 1)) (ms + 1 + 1 + 1) _ (PrimAlpha1.z_ell (ms + 1 + 1))]
    exact PrimAlpha2.B_snd (ms + 1 + 1) hℓ α hprim _
      (SymB2.nz_qsL (ms + 1 + 1) (h' + 1) 0 (ms + 1 + 1) (SymB2.h_le (ms + 1 + 1) (h' + 1) hh) (Nat.zero_add _))
  have hj := PrimAlpha2.j0_zero (ms + 1 + 1) (h' + 1) hh _ _ hA hB jj ε hmod
  have hv : jj.val = 0 := by
    rw [hj]
    exact md_small (ms + 1 + 1 + 1) 0 (Nat.zero_lt_succ _)
  rw [hv, show 0 * M = 0 by lib_nat] at hrel
  rw [← hrel]
  show _ = (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).mul
    (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one (ms + 1 + 1 + 1)) _
  rw [SymG.one_pw]
  exact ((CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).one_mul _).symm

end EisAlphaP

#print axioms EisAlphaP.eis_alpha_of
#print axioms EisAlphaP.eis_alpha_prim

/-
  lang/Euc5D1Spec — T49 (ℓ = 5, degree-one primes): **lang/Euc5D1Rec with the root of π**: besides
  z^(S(x)) = z^(4 k_1 d), x vanishes mod p at w' (Φ_5(w') = 0) with w'^(k_1 d) = w^(k_1), w = g^(t+1) (Euc5Root).
  Original summary of lang/Euc5D1Rec:
  One of x, σ₄x, σ₂x, σ₃x satisfies the P_1 condition h0 (Euc5H0b.h0_four, with red ψ = g^(t+1) of order 5);
  that conjugate has prime norm (Euc5F2, Euc5Sg2P), the corrected norm hypothesis (Euc5NrmB) and is primary
  (Euc5DCj, Euc5Sg2P), so lang/EisFqF applies to it; σ ↔ σ(d) for d = 1, 4, 3, 2 (CycFrob, Euc5Cj, Euc5Sg2Ev),
  and lang/EisConjF.conj_back returns to x: z^(S(x)) = z^(4 k_1 d) for some d ≠ 0.
    d1_spec
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Euc5D1Rec
import lang.Euc5Root
import lang.EisConjF
import lang.Euc5H0b
import lang.Euc5NrmB
import lang.Euc5Sg2P
import lang.Euc5Sg2Ev
import lang.Euc5Deg1
import lang.EisFqY
import lang.NormModN
import lib.Semi

namespace Euc5D1Spec

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob Euc5Ev

/-- **degree-one primes**: z^(S(lift x)) = z^(4 k_1 d) for some d ≠ 0 in 𝔽_5. -/
theorem d1_spec (j Mp t : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (1 + 1 + 1))
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d 5 → d = 1 ∨ d = 5) (hN : j + 1 + 1 = 5 * (t + 1)) (iv : Zp 4 → Zp 4)
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hq2 : k' + 1 + 1 ≠ 2) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = 5 * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs' : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < 5 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp 4) (hgl : OrdMul.Ord (ring 4) gl 4)
    (hc0 : nsm (ring 4) (k' + 1 + 1) (ring 4).one ≠ (ring 4).zero)
    {T : Type} (F : CRing T) (hF : NoZD F) (h10 : F.one ≠ F.zero) (dec : DecidableEq T)
    (hpF : nsm F (k' + 1 + 1) F.one = F.zero)
    (z : T) (hz : pw F z 5 = F.one) (hz1 : z ≠ F.one) :
    ∀ x : Int × Int × Int × Int, Euc5Bal.Nq x = Int.ofNat (j + 1 + 1 + 1) → PrimAlpha1.Prim 3 (lift x) →
      ∃ d : Zp 4, d ≠ (ring 4).zero ∧
        (∃ w' : Zp (j + 1 + 1), Phi (ring (j + 1 + 1)) w' ∧ evF (ring (j + 1 + 1)) w' (cm (ring (j + 1 + 1)) x) = (ring (j + 1 + 1)).zero ∧
          pw (ring (j + 1 + 1)) w' (k 1 * d.val) = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (k 1)) ∧
        pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (lift x)) M)) 4) = pw F z (((1 * k 1) * 4) * d.val)
  | (a0, a1, a2, a3), hNx, hPx => by
    have hk3 : Mp + 1 = (j + 1 + 1 + 1) * ((j + 1 + 1 + 1) * (j + 1 + 1 + 1)) := hM.trans (by
      show (1 * (j + 1 + 1 + 1)) * (j + 1 + 1 + 1) * (j + 1 + 1 + 1) = _
      lib_nat)
    have hred : RedP2.red (j + 1) Mp (TeichN.psiN (j + 1) Mp 2 (t + 1) g) = pw (ring (j + 1 + 1)) g (t + 1) :=
      TeichN.red_psiN (j + 1) Mp _ hk3 hpr 2 (t + 1) g
    have hlt : t + 1 < j + 1 + 1 := by
      rw [hN, show 5 * (t + 1) = (t + 1 + 1) + (4 * t + 3) by lib_nat]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
    have h5 : pw (ring (j + 1 + 1)) (RedP2.red (j + 1) Mp (TeichN.psiN (j + 1) Mp 2 (t + 1) g)) 5 = (ring (j + 1 + 1)).one := by
      have e5 : (t + 1) * 5 = j + 1 + 1 := by
        rw [hN]
        lib_nat
      rw [hred, TwoPower.pwpow, e5]
      exact hg.1
    have h1 : RedP2.red (j + 1) Mp (TeichN.psiN (j + 1) Mp 2 (t + 1) g) ≠ (ring (j + 1 + 1)).one := by
      rw [hred]
      exact NormModN.ord_small (ring (j + 1 + 1)) g (j + 1 + 1) (t + 1) hg (Nat.zero_lt_succ t) hlt
    have hY := EisFqY.y_ell_alpha k' hq 1 hℓ hc0 (j + 1 + 1 + 1) hp (lift (a0, a1, a2, a3)) iv 1
      (Euc5NrmB.nrm_modn (a0, a1, a2, a3) (j + 1 + 1 + 1) hNx iv) e M hqn
    have hu := Euc5Cj.phi_u (ring (k' + 1))
    have hw := Euc5H0b.phi_of_ord (ring (j + 1 + 1)) (ZMod.nozd (j + 1) hpr) _ h5 h1
    have hw' : Phi (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) := by rw [← hred]; exact hw
    match Euc5H0.one_of_four (ring (j + 1 + 1)) (ZMod.nozd (j + 1) hpr) _ hw (a0, a1, a2, a3) (j + 1 + 1 + 1) hNx (Euc5Deg1.cast_p (j + 1)) with
    | Or.inl ev0 =>
      have h0 := Euc5H0b.h0_of (j + 1) Mp _ hk3 (TeichN.psiN (j + 1) Mp 2 (t + 1) g) hw (a0, a1, a2, a3) ev0
      have hrec := EisFqF.eis_fqF j Mp 1 t 1 hM hpr g hg hℓ hN rfl (lift (a0, a1, a2, a3)) iv
        (Euc5NrmB.nrm_modn (a0, a1, a2, a3) (j + 1 + 1 + 1) hNx iv) h0 k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0
        hPx F hF h10 dec hpF z hz hz1
      have h2 : pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (CycGal.gsig LibInt.intR 4 (ring 4).one (lift (a0, a1, a2, a3)))) M)) 4) = pw F z ((1 * k 1) * 4) := by
        rw [CycFrob.gsig_id LibInt.intR 4]
        exact hrec
      exact ⟨(ring 4).one, (Euc5D1Rec.ne_val _ 0 rfl), ⟨_, hw', by rw [← hred]; exact ev0, by rw [show (ring 4).one.val = 1 from rfl, show k 1 * 1 = k 1 by lib_nat]⟩, EisConjF.conj_back k' 1 hℓ gl hgl F hF h10 dec hpF z hz hz1 M (ring 4).one (Euc5D1Rec.ne_val _ 0 rfl) (lift (a0, a1, a2, a3)) hY _ h2⟩
    | Or.inr (Or.inl ev0) =>
      have h0 := Euc5H0b.h0_of (j + 1) Mp _ hk3 (TeichN.psiN (j + 1) Mp 2 (t + 1) g) hw (Euc5Norm.cj (a0, a1, a2, a3)) ev0
      have hrec := EisFqF.eis_fqF j Mp 1 t 1 hM hpr g hg hℓ hN rfl (lift (Euc5Norm.cj (a0, a1, a2, a3))) iv
        (Euc5NrmB.nrm_modn (Euc5Norm.cj (a0, a1, a2, a3)) (j + 1 + 1 + 1) ((Euc5F2.nq_cj (a0, a1, a2, a3)).trans hNx) iv) h0 k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0
        (Euc5DCj.prim_cj (a0, a1, a2, a3) hPx) F hF h10 dec hpF z hz hz1
      have h2 : pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (CycGal.gsig LibInt.intR 4 (StickBB.e 4) (lift (a0, a1, a2, a3)))) M)) 4) = pw F z ((1 * k 1) * 4) := by
        rw [Euc5Cj.phz_gsig_cj (CycRing.cyc (ring (k' + 1)) 4) (CycUnit.u (ring (k' + 1)) 4) hu (a0, a1, a2, a3)]
        exact hrec
      exact ⟨(StickBB.e 4), (Euc5D1Rec.ne_val _ 3 rfl), ⟨_, Euc5Cj.phi4 _ _ hw', Euc5Root.root_cj _ _ hw' (a0, a1, a2, a3) (by rw [← hred]; exact ev0), Euc5Root.pw_cj _ _ hw' (k 1)⟩, EisConjF.conj_back k' 1 hℓ gl hgl F hF h10 dec hpF z hz hz1 M (StickBB.e 4) (Euc5D1Rec.ne_val _ 3 rfl) (lift (a0, a1, a2, a3)) hY _ h2⟩
    | Or.inr (Or.inr (Or.inl ev0)) =>
      have h0 := Euc5H0b.h0_of (j + 1) Mp _ hk3 (TeichN.psiN (j + 1) Mp 2 (t + 1) g) hw (Euc5Norm.sg2 (a0, a1, a2, a3)) ev0
      have hrec := EisFqF.eis_fqF j Mp 1 t 1 hM hpr g hg hℓ hN rfl (lift (Euc5Norm.sg2 (a0, a1, a2, a3))) iv
        (Euc5NrmB.nrm_modn (Euc5Norm.sg2 (a0, a1, a2, a3)) (j + 1 + 1 + 1) ((Euc5Sg2P.nq_sg2 (a0, a1, a2, a3)).trans hNx) iv) h0 k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0
        (Euc5Sg2P.prim_sg2 (a0, a1, a2, a3) hPx) F hF h10 dec hpF z hz hz1
      have h2 : pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (CycGal.gsig LibInt.intR 4 (mk 4 3) (lift (a0, a1, a2, a3)))) M)) 4) = pw F z ((1 * k 1) * 4) := by
        rw [Euc5Sg2Ev.phz_gsig_sg2 (CycRing.cyc (ring (k' + 1)) 4) (CycUnit.u (ring (k' + 1)) 4) hu (a0, a1, a2, a3)]
        exact hrec
      exact ⟨(mk 4 3), (Euc5D1Rec.ne_val _ 2 rfl), ⟨_, Euc5Sg2Ev.phi2 _ _ hw', Euc5Root.root_sg2 _ _ hw' (a0, a1, a2, a3) (by rw [← hred]; exact ev0), Euc5Root.pw_sg2 _ _ hw' (k 1)⟩, EisConjF.conj_back k' 1 hℓ gl hgl F hF h10 dec hpF z hz hz1 M (mk 4 3) (Euc5D1Rec.ne_val _ 2 rfl) (lift (a0, a1, a2, a3)) hY _ h2⟩
    | Or.inr (Or.inr (Or.inr ev0)) =>
      have h0 := Euc5H0b.h0_of (j + 1) Mp _ hk3 (TeichN.psiN (j + 1) Mp 2 (t + 1) g) hw (Euc5Norm.sg3 (a0, a1, a2, a3)) ev0
      have hrec := EisFqF.eis_fqF j Mp 1 t 1 hM hpr g hg hℓ hN rfl (lift (Euc5Norm.sg3 (a0, a1, a2, a3))) iv
        (Euc5NrmB.nrm_modn (Euc5Norm.sg3 (a0, a1, a2, a3)) (j + 1 + 1 + 1) ((Euc5Sg2P.nq_sg3 (a0, a1, a2, a3)).trans hNx) iv) h0 k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0
        (Euc5Sg2P.prim_sg3 (a0, a1, a2, a3) hPx) F hF h10 dec hpF z hz hz1
      have h2 : pw F z (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) 3 gl F (CycBase.evI (ring (k' + 1)) F (FpEmb.emb F (k' + 1)) 4 z) dec
        (pw (CycRing.cyc (ring (k' + 1)) 4) (CycEis.phz (CycRing.cyc (ring (k' + 1)) 4) 4 (CycUnit.u (ring (k' + 1)) 4) (CycGal.gsig LibInt.intR 4 (mk 4 2) (lift (a0, a1, a2, a3)))) M)) 4) = pw F z ((1 * k 1) * 4) := by
        rw [Euc5Sg2Ev.phz_gsig_sg3 (CycRing.cyc (ring (k' + 1)) 4) (CycUnit.u (ring (k' + 1)) 4) hu (a0, a1, a2, a3)]
        exact hrec
      exact ⟨(mk 4 2), (Euc5D1Rec.ne_val _ 1 rfl), ⟨_, Euc5Sg2Ev.phi2 _ _ (Euc5Cj.phi4 _ _ hw'), Euc5Root.root_sg3 _ _ hw' (a0, a1, a2, a3) (by rw [← hred]; exact ev0), Euc5Root.pw_sg3 _ _ hw' (k 1)⟩, EisConjF.conj_back k' 1 hℓ gl hgl F hF h10 dec hpF z hz hz1 M (mk 4 2) (Euc5D1Rec.ne_val _ 1 rfl) (lift (a0, a1, a2, a3)) hY _ h2⟩

end Euc5D1Spec

#print axioms Euc5D1Rec.ne_val
#print axioms Euc5D1Rec.d1_rec

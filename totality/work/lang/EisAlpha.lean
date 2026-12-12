/-
  lang/EisAlpha — T49 (general ℓ ≥ 5): **Eisenstein's reciprocity transported from A to a prime element α of
  norm p**, in global-symbol form.
  ℓ = ms + 4 and p = j + 3 primes, p ≡ 1 (mod ℓ), α ∈ ℤ[C_ℓ] with N(α) ≡ p (mod N) and α ∈ P_1, q = k' + 2 a prime with
  q^e = ℓM + 1, (q − 1) | M, M even; E = 𝔽_q[C_ℓ]/(N), u = [σ], g_ℓ a generator of 𝔽_ℓ^×,
  G(W) = Π_i τ(g_ℓ^i)(W)^(g_ℓ^i) (lang/SymG), Y = φ_u(α)^M. Then, with j₀ from A ≡ ±σ^(j₀) B (lang/StickInst),
    (u^(j₀ M))^(ℓ−1) · G(Y) = (u^T)^(ℓ−1),     T = Σ_c k_c (ℓ − 1 − c)          (eis_alpha)
  where u^(k_c) is the symbol of q^(−e) at P_c (EisRecA). For g_ℓ a generator, G(Y) is u^(f·s) with ζ^s = (α/q)_ℓ
  (product over all primes above q; checked numerically in work/data/t49/globsym_test.py), so for primary α
  (j₀ ≡ 0) this is (α/q)_ℓ expressed through the q-symbols at the primes P_c — Eisenstein's reciprocity for α.
    nsm_pow       (a^e)·1 = (a·1)^e in 𝔽_ℓ
    q_order       q^e = ℓM + 1 ⇒ (q·1)^e = 1 in 𝔽_ℓ
    G_eps         ε = ±1, M even ⇒ G((ε·1)^M) = 1
    G_Bsym        G(φ_u(B)^M) = G(Y)
    eis_alpha     the reciprocity relation above
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SymB2
import lang.SymY
import lang.PhzModN
import lang.StickInst
import lang.EisRecV
import lib.RingTac
import lib.Semi
import lib.IntRing

namespace EisAlpha

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

theorem nsm_pow (n a : Nat) : ∀ e, nsm (ring (n + 1)) (a ^ e) (ring (n + 1)).one = pw (ring (n + 1)) (nsm (ring (n + 1)) a (ring (n + 1)).one) e
  | 0 => by
    show nsm (ring (n + 1)) 1 (ring (n + 1)).one = (ring (n + 1)).one
    show (ring (n + 1)).add (ring (n + 1)).zero (ring (n + 1)).one = _
    lib_ring
  | e + 1 => by
    show nsm (ring (n + 1)) (a ^ e * a) (ring (n + 1)).one = (ring (n + 1)).mul (pw (ring (n + 1)) (nsm (ring (n + 1)) a (ring (n + 1)).one) e) (nsm (ring (n + 1)) a (ring (n + 1)).one)
    rw [SymB2.nu_mul, nsm_pow n a e]

/-- **(q·1)^e = 1 in 𝔽_ℓ** when q^e = ℓM + 1. -/
theorem q_order (n q e M : Nat) (h : q ^ e = (n + 1 + 1) * M + 1) :
    pw (ring (n + 1)) (nsm (ring (n + 1)) q (ring (n + 1)).one) e = (ring (n + 1)).one := by
  rw [← nsm_pow, h]
  show (ring (n + 1)).add (nsm (ring (n + 1)) ((n + 1 + 1) * M) (ring (n + 1)).one) (ring (n + 1)).one = _
  rw [SymB2.nu_mul, ZMod.char_p (n + 1)]
  lib_ring

/-- **φ_u(α) is a unit in E** when N(α) ≡ p·1 (mod N) (p ≢ 0 mod q): the first factor of the norm list is σ(1)α = α,
and φ_u kills N (PhzModN). -/
theorem unit_alpha (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (n p : Nat)
    (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)
    (hp : nsm (ring (k' + 1)) p (ring (k' + 1)).one ≠ (ring (k' + 1)).zero)
    (α : V Int (n + 1 + 1)) (iv : Zp (n + 1) → Zp (n + 1)) (h : Nat)
    (hN : ModN.ModN (n + 1) (NormEval.nrm (n + 1) α (BbarVal.nlist (n + 1) iv (StickQs.qsL n 0 n (h + 1))))
      (nsm (gring LibInt.intR (n + 1)) p (gring LibInt.intR (n + 1)).one)) :
    ∃ v, (CycRing.cyc (ring (k' + 1)) (n + 1)).mul
        (CycEis.phz (CycRing.cyc (ring (k' + 1)) (n + 1)) (n + 1) (CycUnit.u (ring (k' + 1)) (n + 1)) α) v
        = (CycRing.cyc (ring (k' + 1)) (n + 1)).one := by
  obtain ⟨rest, hr⟩ : ∃ rest, NormEval.nrm (n + 1) α (BbarVal.nlist (n + 1) iv (StickQs.qsL n 0 n (h + 1)))
      = (gring LibInt.intR (n + 1)).mul (CycGal.gsig LibInt.intR (n + 1) (ring (n + 1)).one α) rest := ⟨_, rfl⟩
  rw [hr, CycFrob.gsig_id] at hN
  have h2 := PhzModN.phz_modn (CycRing.cyc (ring (k' + 1)) (n + 1)) (n + 1) (CycUnit.u (ring (k' + 1)) (n + 1))
    (PhzModN.sum_u (ring (k' + 1)) n hℓ) _ _ hN
  rw [CycEis.phz_mul _ (n + 1) _ (CycUnit.u_ell (ring (k' + 1)) (n + 1)), NormEval.phz_nsm] at h2
  exact SymY.unit_of_mul (n + 1) k' hq p hp _ _ h2

variable {R : Type} (K : CRing R) (n : Nat) (gl : Zp (n + 1)) (hgl : OrdMul.Ord (ring (n + 1)) gl (n + 1))

include hgl in
/-- **G((ε·1)^M) = 1** for ε = ±1 and M even. -/
theorem G_eps (ε : Int) (hε : ε = 1 ∨ ε = -1) (M' : Nat) :
    SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (castZ (CycRing.cyc K (n + 1)) ε) (M' + M')) = (CycRing.cyc K (n + 1)).one := by
  have hsq : (CycRing.cyc K (n + 1)).mul (castZ (CycRing.cyc K (n + 1)) ε) (castZ (CycRing.cyc K (n + 1)) ε)
      = (CycRing.cyc K (n + 1)).one := by
    rw [← HasseDavenport.castZ_mul]
    have e1 : ε * ε = 1 := by
      cases hε with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    rw [e1]
    show (CycRing.cyc K (n + 1)).add (CycRing.cyc K (n + 1)).one (CycRing.cyc K (n + 1)).zero = _
    lib_ring
  rw [SymG.pw_add, ← Frobenius.pw_mul, hsq, SymG.one_pw]
  exact SymB1.G_one K n gl hgl

variable (hℓ : ∀ d, Dv d (n + 1 + 1) → d = 1 ∨ d = n + 1 + 1)

include hgl hℓ in
/-- **G(φ_u(B)^M) = G(Y)** for the Stickelberger product B (ℓ − 1 = 2h), Y = φ_u(α)^M, Y^ℓ = 1. -/
theorem G_Bsym (h : Nat) (hh : n + 1 = h + h) (α : V Int (n + 1 + 1)) (M : Nat)
    (hY : pw (CycRing.cyc K (n + 1)) (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M) (n + 1 + 1)
      = (CycRing.cyc K (n + 1)).one) :
    SymG.G K n gl (pw (CycRing.cyc K (n + 1))
        (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1))
          (AbsPair.Bp (gring LibInt.intR (n + 1)) (StickBB.ents (n + 1) α (StickQs.qsL n 0 n h)))) M)
      = SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M) := by
  rw [PhzPw.phz_Bp (CycRing.cyc K (n + 1)) (n + 1) _ (CycUnit.u_ell K (n + 1))]
  rw [SymB1.G_evB K n gl hgl hℓ α M hY _ (SymB2.nz_qsL n h 0 n (SymB2.h_le n h hh) (Nat.zero_add n))]
  have hG : pw (CycRing.cyc K (n + 1)) (SymG.G K n gl (pw (CycRing.cyc K (n + 1)) (CycEis.phz (CycRing.cyc K (n + 1)) (n + 1) (CycUnit.u K (n + 1)) α) M))
      (n + 1 + 1) = (CycRing.cyc K (n + 1)).one := by
    rw [← SymB1.G_pw K n gl hgl, hY]
    exact SymB1.G_one K n gl hgl
  rw [← GEval.pw_md (CycRing.cyc K (n + 1)) (n + 1) _ hG]
  have e1 : md (n + 1) (SymB1.expo n (StickQs.qsL n 0 n h)) = 1 :=
    (ZMod.nsm_one_val (n + 1) _).symm.trans ((congrArg Subtype.val (SymB2.expo_one n hℓ h hh)).trans
      (md_small (n + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ n))))
  rw [e1]
  show (CycRing.cyc K (n + 1)).mul (CycRing.cyc K (n + 1)).one _ = _
  exact (CycRing.cyc K (n + 1)).one_mul _

end EisAlpha

namespace EisAlpha

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob
open LibRing (castZ castN)

/-- **Eisenstein's reciprocity for α (global-symbol form)**: A ≡ ±σ^(j₀)B (mod N) and φ_u(A)^M = u^T give
(u^(j₀M))^(ℓ−1)·G(φ_u(α)^M) = (u^T)^(ℓ−1) in E = 𝔽_q[C_ℓ]/(N). -/
theorem eis_alpha (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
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
    (M' : Nat) (hM' : M = M' + M') :
    ∃ jj : Zp (ms + 1 + 1 + 1),
      (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)).mul
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) (jj.val * M)) (ms + 1 + 1 + 1))
          (SymG.G (ring (k' + 1)) (ms + 1 + 1) gl
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
              (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
        = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1))
              (SymProdW.T k (EisRecV.vS (ms + 1 + 1)) (ms + 1 + 1 + 1))) (ms + 1 + 1 + 1) := by
  obtain ⟨jj, ε, hε, hmod⟩ := StickInst.stick_inst j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0
  refine ⟨jj, ?_⟩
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

end EisAlpha

#print axioms EisAlpha.nsm_pow
#print axioms EisAlpha.q_order
#print axioms EisAlpha.unit_alpha
#print axioms EisAlpha.G_eps
#print axioms EisAlpha.G_Bsym
#print axioms EisAlpha.eis_alpha

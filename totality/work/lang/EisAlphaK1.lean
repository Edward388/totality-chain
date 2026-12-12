/-
  lang/EisAlphaK1 — T49 (general ℓ ≥ 5): **Eisenstein's reciprocity for a primary prime element α of norm p,
  with the P_1 symbol on the right**: α ∈ P_1, so the Stickelberger-weighted product of the q-symbols at the P_c
  collapses to the q-symbol at P_1 (lang/SymProdZ):
    G(φ_u(α)^M) = (u^(k_1))^(ℓ−1)       in E = 𝔽_q[C_ℓ]/(N),
  where u^(k_1) is (q^(−e)/P_1)_ℓ = (q^(−e)/α)_ℓ (z^(k_1) = (q^(−e))^((p−1)/ℓ)) and G(φ_u(α)^M) is the product over
  all primes above q of (α/𝔮)_ℓ (lang/SymG; work/data/t49/globsym_test.py).
    eis_alpha_k1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisAlphaP

namespace EisAlphaK1

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

/-- **(α/q) = (q^(−e)/α)** in global-symbol form, α primary of norm p in P_1. -/
theorem eis_alpha_k1 (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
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
            (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) (1 * k 1)) (ms + 1 + 1 + 1) := by
  rw [EisAlphaP.eis_alpha_prim j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0 k' hq e hQ M hqn hp s hs k hk gl hgl hc0 M' hM' hprim h2 ht]
  have hj : pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) (1 * k 1)
      = pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1) :=
    (SymProdZ.pw_pw (ring (j + 1 + 1)) _ 1 (k 1)).symm.trans (hk 1 (Nat.le_refl 1) (Nat.succ_lt_succ (Nat.succ_pos _)))
  rw [SymProdZ.sym_prod_z (ms + 1) hℓ (ring (j + 1 + 1)) _ _ (SymPsi.z_ord (j + 1) (ms + 1) t g hg hN) (1 * k 1) hj k
    (EisRecV.vS (ms + 1 + 1)) hk (EisRecV.vS_spec (ms + 1 + 1)) (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
    (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u_ell (ring (k' + 1)) (ms + 1 + 1 + 1))]

end EisAlphaK1

#print axioms EisAlphaK1.eis_alpha_k1

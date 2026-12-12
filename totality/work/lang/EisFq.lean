/-
  lang/EisFq — T49 (symbols at a prime, step 5): **Eisenstein's reciprocity at a prime of degree one above q**.
  For z ∈ 𝔽_q of order ℓ (so ℓ | q − 1), evaluation at z is a ring map ρ_z : 𝔽_q[C_ℓ]/(N) → 𝔽_q (CycEvalK), and
  ρ_z∘τ(g^i) runs over the primes above q. With the symbols s_i of φ_u(α)^M at these primes computed by a decidable
  search (EisRhoF, no choice), for a primary prime α of norm p
    z^(Σ_(i<ℓ−1) s_i) = z^(k_1 (ℓ−1)),      u^(k_1) = (q^(−e)/α)_ℓ.
    one_ne, decZ, gs_z, eis_fq
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.EisRhoF
import lang.CycEvalK

namespace EisFq

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem one_ne (k : Nat) : (ring (k + 1)).one ≠ (ring (k + 1)).zero := fun e => by
  have e0 : md (k + 1) 1 = md (k + 1) 0 := congrArg Subtype.val e
  rw [md_small (k + 1) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ k))] at e0
  exact Nat.noConfusion e0

/-- decidable equality on 𝔽_p. -/
def decZ (k : Nat) : DecidableEq (Zp k) := fun a b =>
  match Nat.decEq a.val b.val with
  | isTrue h => isTrue (Subtype.ext h)
  | isFalse h => isFalse (fun e => h (congrArg Subtype.val e))

/-- **Σ_(a<ℓ) z^a = 0** for z ≠ 1 of order dividing ℓ in 𝔽_q. -/
theorem gs_z (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (n : Nat) (z : Zp (k' + 1))
    (hz : pw (ring (k' + 1)) z (n + 1) = (ring (k' + 1)).one) (hz1 : z ≠ (ring (k' + 1)).one) : CycChar.gs (ring (k' + 1)) z (n + 1) = (ring (k' + 1)).zero :=
  CycEis.gs_zero (ring (k' + 1)) (nozd k' hq) z hz1 (n + 1) hz

/-- **Eisenstein's reciprocity at the primes of degree one above q**. -/
theorem eis_fq (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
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
    (k' : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hq2 : k' + 1 + 1 ≠ 2) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs' : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (hprim : PrimAlpha1.Prim (ms + 1 + 1) α)
    (z : Zp (k' + 1)) (hz : pw (ring (k' + 1)) z (ms + 1 + 1 + 1 + 1) = (ring (k' + 1)).one) (hz1 : z ≠ (ring (k' + 1)).one) :
    pw (ring (k' + 1)) z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z) (decZ (k' + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
          (ms + 1 + 1 + 1))
      = pw (ring (k' + 1)) z ((1 * k 1) * (ms + 1 + 1 + 1)) := by
  have hs := gs_z k' hq (ms + 1 + 1 + 1) z hz hz1
  have hu := CycEvalK.evK_u (ring (k' + 1)) (ms + 1 + 1 + 1) z hz hs
  have h := EisRhoF.eis_rho_field j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0 k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0
    hprim (ring (k' + 1)) (CycEvalK.evK (ring (k' + 1)) (ms + 1 + 1 + 1) z) (CycEvalK.evK_mul (ring (k' + 1)) (ms + 1 + 1 + 1) z hz hs)
    (CycEvalK.evK_one (ring (k' + 1)) (ms + 1 + 1 + 1) z hz hs) (nozd k' hq) (one_ne k') (decZ (k' + 1)) (by rw [hu]; exact hz1)
  rw [hu] at h
  exact h

end EisFq

#print axioms EisFq.one_ne
#print axioms EisFq.gs_z
#print axioms EisFq.eis_fq

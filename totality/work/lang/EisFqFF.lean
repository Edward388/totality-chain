/-
  lang/EisFqFF — T49 (residue fields of degree f > 1): **Eisenstein's reciprocity in every finite field of the
  interface of order q^(N+1) with ℓ | q^(N+1) − 1**: such a field has characteristic q (lang/FFChar), an element z of
  order ℓ (FinCyclic.split_pow_ff), and the residue map ρ_z of lang/EisFqF. With the tower 𝔽_(q^(2^k)) of
  lang/FieldTower (order lang/TowerCard) this covers every prime above q whose residue degree divides 2^k.
    eis_ff
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.EisFqF
import lang.FFChar
import lib.RingTac

namespace EisFqFF

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob FinField

/-- **Eisenstein's reciprocity in a finite field of order q^(N+1) with ℓ | q^(N+1) − 1**: an element z of order ℓ
    exists, and the computed symbols at the primes ρ_z∘τ(g^i) satisfy z^(Σ s_i) = z^(k_1(ℓ−1)). -/
theorem eis_ff (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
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
    {R : Type} [dec : DecidableEq R] (F : FF R) (N : Nat) (hcard : 2 * F.h + 1 = (k' + 1 + 1) ^ (N + 1))
    (hdv : Dv (ms + 1 + 1 + 1 + 1) (2 * F.h)) :
    ∃ z, pw F.K z (ms + 1 + 1 + 1 + 1) = F.K.one ∧ z ≠ F.K.one ∧ pw F.K z
        (SymRho.sumN (EisRhoF.syF (ring (k' + 1)) (ms + 1 + 1) gl F.K (CycBase.evI (ring (k' + 1)) F.K (FpEmb.emb F.K (k' + 1)) (ms + 1 + 1 + 1) z) dec
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M))
          (ms + 1 + 1 + 1))
      = pw F.K z ((1 * k 1) * (ms + 1 + 1 + 1)) := by
  have h10 : F.K.one ≠ F.K.zero := fun e => F.ne_pm (by
    rw [e]
    show F.K.neg F.K.zero = F.K.zero
    lib_ring)
  have hpF := FFChar.char_q F (k' + 1 + 1) N hcard
  have hd : Dv ((ms + 1 + 1 + 1 + 1) ^ (0 + 1)) (2 * F.h) := by
    rw [show (ms + 1 + 1 + 1 + 1) ^ (0 + 1) = ms + 1 + 1 + 1 + 1 by
      show 1 * (ms + 1 + 1 + 1 + 1) = ms + 1 + 1 + 1 + 1
      lib_nat]
    exact hdv
  obtain ⟨y, hy1, hy0⟩ := FinCyclic.split_pow_ff F (ms + 1 + 1) 0 hd
  have hz : pw F.K y (ms + 1 + 1 + 1 + 1) = F.K.one := by
    rw [show ms + 1 + 1 + 1 + 1 = (ms + 1 + 1 + 1 + 1) ^ (0 + 1) by
      show ms + 1 + 1 + 1 + 1 = 1 * (ms + 1 + 1 + 1 + 1)
      lib_nat]
    exact hy1
  have hz1 : y ≠ F.K.one := fun e => hy0 (by
    show F.K.mul F.K.one y = F.K.one
    rw [e]
    exact F.K.one_mul _)
  exact ⟨y, hz, hz1, EisFqF.eis_fqF j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0 k' hq hq2 e hQ M hqn hp s hs' k hk gl hgl hc0
    hprim F.K F.nozd h10 dec hpF y hz hz1⟩

end EisFqFF

#print axioms EisFqFF.eis_ff

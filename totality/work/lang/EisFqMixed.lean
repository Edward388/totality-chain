/-
  lang/EisFqMixed — T49 (residue fields of degree f > 1): **Eisenstein's reciprocity at every prime above q whose
  residue degree f has only the prime factors 2 and 3** (q = 2m + 3, q not 0 mod 3): the mixed tower field of order
  q^(2^(L+1)·3^b) (lang/MixedCard) with f | 2^(L+1)·3^b satisfies ℓ | |F^×|, so lang/EisFqFF applies.
    pow_one_mul      q^e = ℓM + 1 ⇒ q^(ec) = ℓM' + 1
    pow_succ_ex      (x+1)^n = N + 1
    mixed_pos        2^(L+1)·3^b = N + 1
    eis_mixed
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.EisFqFF
import lang.MixedCard

namespace EisFqMixed

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob FinField MixedTower

theorem pow_one_mul (q l e M : Nat) (h : q ^ e = l * M + 1) : ∀ c, ∃ M', q ^ (e * c) = l * M' + 1
  | 0 => ⟨0, by
    show 1 = l * 0 + 1
    lib_nat⟩
  | c + 1 => by
    match pow_one_mul q l e M h c with
    | ⟨M', hM'⟩ =>
      exact ⟨M' * l * M + M' + M, by
        show q ^ (e * c + e) = _
        rw [TowerCard.pow_add', hM', h]
        lib_nat⟩

theorem pow_succ_ex (x : Nat) : ∀ n, ∃ N, (x + 1) ^ n = N + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    match pow_succ_ex x n with
    | ⟨N, h⟩ =>
      exact ⟨N * x + N + x, by
        show (x + 1) ^ n * (x + 1) = _
        rw [h]
        lib_nat⟩

theorem mixed_pos (L b : Nat) : ∃ N, 2 ^ (L + 1) * 3 ^ b = N + 1 := by
  match pow_succ_ex 1 (L + 1), pow_succ_ex 2 b with
  | ⟨A, hA⟩, ⟨B, hB⟩ =>
    exact ⟨A * B + A + B, by
      show (1 + 1) ^ (L + 1) * (2 + 1) ^ b = _
      rw [hA, hB]
      lib_nat⟩

/-- **Eisenstein's reciprocity at primes of residue degree f | 2^(L+1)·3^b**: in the mixed tower field of order
    q^(2^(L+1)·3^b) an element z of order ℓ exists and the computed symbols satisfy z^(Σ s_i) = z^(k_1(ℓ−1)). -/
theorem eis_mixed (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
    (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (g : Zp (j + 1 + 1)) (hg : OrdMul.Ord (ring (j + 1 + 1)) g (j + 1 + 1))
    (hℓ : ∀ d, Dv d (ms + 1 + 1 + 1 + 1) → d = 1 ∨ d = ms + 1 + 1 + 1 + 1)
    (hNj : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1))
    (α : V Int (ms + 1 + 1 + 1 + 1)) (iv : Zp (ms + 1 + 1 + 1) → Zp (ms + 1 + 1 + 1))
    (hNα : ModN.ModN (ms + 1 + 1 + 1) (NormEval.nrm (ms + 1 + 1 + 1) α
        (BbarVal.nlist (ms + 1 + 1 + 1) iv (StickQs.qsL (ms + 1 + 1) 0 (ms + 1 + 1) (h' + 1))))
      (nsm (gring LibInt.intR (ms + 1 + 1 + 1)) (j + 1 + 1 + 1) (gring LibInt.intR (ms + 1 + 1 + 1)).one))
    (h0 : RedP2.red (j + 1) Mp (ConjUnit.Y Mp (ms + 1 + 1 + 1) (TeichN.psiN (j + 1) Mp (ms + 1) (t + 1) g) α
        (ring (ms + 1 + 1 + 1)).one) = (ring (j + 1 + 1)).zero)
    (m : Nat) (hq : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (hq2 : 2 * m + 1 + 1 + 1 ≠ 2) (e : Nat)
    (hQ : nsm (ring (j + 1 + 1)) ((2 * m + 1 + 1 + 1) ^ e) (ring (j + 1 + 1)).one ≠ (ring (j + 1 + 1)).zero)
    (M : Nat) (hqn : (2 * m + 1 + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1)
    (hp : nsm (ring (2 * m + 1 + 1)) (j + 1 + 1 + 1) (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (s : Nat) (hs' : M = (2 * m + 1 + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((2 * m + 1 + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (2 * m + 1 + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (hprim : PrimAlpha1.Prim (ms + 1 + 1) α)
    (h3 : (∃ t, m = 3 * t + 1) ∨ (∃ t, m = 3 * t + 2)) (L b c : Nat) (hf : 2 ^ (L + 1) * 3 ^ b = e * c) :
    ∃ G : @FF (C m L b) (instDecC m L b),
      ∃ z, pw G.K z (ms + 1 + 1 + 1 + 1) = G.K.one ∧ z ≠ G.K.one ∧ pw G.K z
        (SymRho.sumN (EisRhoF.syF (ring (2 * m + 1 + 1)) (ms + 1 + 1) gl G.K (CycBase.evI (ring (2 * m + 1 + 1)) G.K (FpEmb.emb G.K (2 * m + 1 + 1)) (ms + 1 + 1 + 1) z) (instDecC m L b)
          (pw (CycRing.cyc (ring (2 * m + 1 + 1)) (ms + 1 + 1 + 1))
            (CycEis.phz (CycRing.cyc (ring (2 * m + 1 + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (2 * m + 1 + 1)) (ms + 1 + 1 + 1)) α) M))
          (ms + 1 + 1 + 1))
      = pw G.K z ((1 * k 1) * (ms + 1 + 1 + 1))  := by
  match MixedCard.mixed_card m hq h3 L b, mixed_pos L b with
  | ⟨G, _, hc⟩, ⟨N, hNp⟩ =>
    have hcard : 2 * G.h + 1 = (2 * m + 1 + 1 + 1) ^ (N + 1) := by rw [hc, hNp]
    match pow_one_mul (2 * m + 1 + 1 + 1) (ms + 1 + 1 + 1 + 1) e M hqn c with
    | ⟨M', hM'⟩ =>
      have e1 : 2 * G.h + 1 = (ms + 1 + 1 + 1 + 1) * M' + 1 := by rw [hc, hf, hM']
      have hdv : Dv (ms + 1 + 1 + 1 + 1) (2 * G.h) := ⟨M', by
        apply FermatUnique.add_cancel 1
        rw [show 1 + 2 * G.h = 2 * G.h + 1 by lib_nat, e1]
        lib_nat⟩
      exact ⟨G, @EisFqFF.eis_ff j Mp ms t h' hM hpr g hg hℓ hNj hh α iv hNα h0 (2 * m + 1) hq hq2 e hQ M hqn hp s hs' k hk
        gl hgl hc0 hprim _ (instDecC m L b) G N hcard hdv⟩

end EisFqMixed

#print axioms EisFqMixed.pow_one_mul
#print axioms EisFqMixed.pow_succ_ex
#print axioms EisFqMixed.mixed_pos
#print axioms EisFqMixed.eis_mixed

/-
  lang/EisAlphaFin — T49 (general ℓ ≥ 5): **Eisenstein's reciprocity for a primary prime element α of norm p**,
  with the parity hypotheses of lang/EisAlphaK1 derived from primality: p − 1 = ℓ(t + 1) has t + 1 even (p odd),
  and M = (q^e − 1)/ℓ is even (q odd).
    odd_ne_even    a + a + 1 ≠ b + b
    parity         every n is a + a or a + a + 1
    odd_mul        (2c + 1)(2a + 1) is odd
    odd_pow        (2b + 1)^e is odd
    t_even         t + 1 is even
    M_even         M is even (q ≠ 2)
    eis_alpha_fin  G(φ_u(α)^M) = (u^(k_1))^(ℓ−1)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.EisAlphaK1
import lib.Semi

namespace EisAlphaFin

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

theorem odd_ne_even : ∀ a b : Nat, a + a + 1 ≠ b + b
  | 0, 0, h => Nat.noConfusion h
  | 0, b + 1, h => by
    have h' : 0 + 0 + 1 = b + b + 1 + 1 := h.trans (by lib_nat)
    exact Nat.noConfusion (Nat.succ.inj h')
  | a + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    have h' : a + a + 1 + 1 + 1 = b + b + 1 + 1 := (show a + a + 1 + 1 + 1 = a + 1 + (a + 1) + 1 by lib_nat).trans
      (h.trans (by lib_nat))
    exact odd_ne_even a b (Nat.succ.inj (Nat.succ.inj h'))

theorem parity : ∀ n : Nat, (∃ a, n = a + a) ∨ (∃ a, n = a + a + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 => by
    cases parity n with
    | inl h =>
      obtain ⟨a, ha⟩ := h
      exact Or.inr ⟨a, by rw [ha]⟩
    | inr h =>
      obtain ⟨a, ha⟩ := h
      exact Or.inl ⟨a + 1, by rw [ha]; lib_nat⟩

theorem odd_mul (c a : Nat) : (c + c + 1) * (a + a + 1) = (2 * c * a + c + a) + (2 * c * a + c + a) + 1 := by lib_nat

theorem odd_pow (b : Nat) : ∀ e, ∃ c, (b + b + 1) ^ e = c + c + 1
  | 0 => ⟨0, rfl⟩
  | e + 1 => by
    obtain ⟨c, hc⟩ := odd_pow b e
    refine ⟨2 * c * b + c + b, ?_⟩
    show (b + b + 1) ^ e * (b + b + 1) = _
    rw [hc]
    exact odd_mul c b

/-- a prime P ≠ 2 is odd. -/
theorem prime_odd (P : Nat) (hP : ∀ d, Dv d P → d = 1 ∨ d = P) (h2 : P ≠ 2) : ∃ b, P = b + b + 1 := by
  cases parity P with
  | inr h => exact h
  | inl h =>
    obtain ⟨a, ha⟩ := h
    cases hP 2 ⟨a, by rw [ha]; lib_nat⟩ with
    | inl h1 => exact absurd h1 (fun e => Nat.noConfusion (Nat.succ.inj e))
    | inr h1 => exact absurd h1.symm h2

/-- **t + 1 is even**: p = j + 3 prime, p − 1 = ℓ(t + 1), ℓ = 2(h' + 1) + 1. -/
theorem t_even (j ms t h' : Nat) (hpr : ∀ d, Dv d (j + 1 + 1 + 1) → d = 1 ∨ d = j + 1 + 1 + 1)
    (hN : j + 1 + 1 = (ms + 1 + 1 + 1 + 1) * (t + 1)) (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1)) :
    ∃ a, t + 1 = 2 * a := by
  cases parity (t + 1) with
  | inl h =>
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [ha]; lib_nat⟩
  | inr h =>
    obtain ⟨a, ha⟩ := h
    exfalso
    have hl : ms + 1 + 1 + 1 + 1 = (h' + 1) + (h' + 1) + 1 := by rw [← hh]
    have e : j + 1 + 1 = (2 * (h' + 1) * a + (h' + 1) + a) + (2 * (h' + 1) * a + (h' + 1) + a) + 1 := by
      rw [hN, hl, ha]; exact odd_mul (h' + 1) a
    have hodd := prime_odd (j + 1 + 1 + 1) hpr (fun e2 => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e2)))
    obtain ⟨b, hb⟩ := hodd
    apply odd_ne_even b (2 * (h' + 1) * a + (h' + 1) + a + 1)
    rw [← hb, e]
    lib_nat

/-- **M is even**: q = k' + 2 an odd prime, q^e = ℓM + 1, ℓ odd. -/
theorem M_even (ms h' k' e M : Nat) (hq : ∀ d, Dv d (k' + 1 + 1) → d = 1 ∨ d = k' + 1 + 1) (hq2 : k' + 1 + 1 ≠ 2)
    (hh : ms + 1 + 1 + 1 = (h' + 1) + (h' + 1)) (hqn : (k' + 1 + 1) ^ e = (ms + 1 + 1 + 1 + 1) * M + 1) :
    ∃ M', M = M' + M' := by
  cases parity M with
  | inl h => exact h
  | inr h =>
    obtain ⟨a, ha⟩ := h
    exfalso
    obtain ⟨b, hb⟩ := prime_odd (k' + 1 + 1) hq hq2
    obtain ⟨c, hc⟩ := odd_pow b e
    have hl : ms + 1 + 1 + 1 + 1 = (h' + 1) + (h' + 1) + 1 := by rw [← hh]
    apply odd_ne_even c (2 * (h' + 1) * a + (h' + 1) + a + 1)
    rw [← hc, ← hb, hqn, hl, ha, odd_mul (h' + 1) a]
    lib_nat

/-- **Eisenstein's reciprocity for a primary prime element α of norm p**: G(φ_u(α)^M) = (u^(k_1))^(ℓ−1),
u^(k_1) = (q^(−e)/α)_ℓ; q an odd prime, ℓ ≥ 5, p ≡ 1 (mod ℓ). -/
theorem eis_alpha_fin (j Mp ms t h' : Nat) (hM : Mp + 1 = (j + 1 + 1 + 1) ^ (ms + 1 + 1))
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
    (hp : nsm (ring (k' + 1)) (j + 1 + 1 + 1) (ring (k' + 1)).one ≠ (ring (k' + 1)).zero) (s : Nat) (hs : M = (k' + 1) * s)
    (k : Nat → Nat)
    (hk : ∀ c, 1 ≤ c → c < ms + 1 + 1 + 1 + 1 →
      pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) (pw (ring (j + 1 + 1)) g (t + 1)) c) (k c)
        = pw (ring (j + 1 + 1))
            (pw (ring (j + 1 + 1)) (nsm (ring (j + 1 + 1)) ((k' + 1 + 1) ^ e) (ring (j + 1 + 1)).one) (j + 1)) (t + 1))
    (gl : Zp (ms + 1 + 1 + 1)) (hgl : OrdMul.Ord (ring (ms + 1 + 1 + 1)) gl (ms + 1 + 1 + 1))
    (hc0 : nsm (ring (ms + 1 + 1 + 1)) (k' + 1 + 1) (ring (ms + 1 + 1 + 1)).one ≠ (ring (ms + 1 + 1 + 1)).zero)
    (hprim : PrimAlpha1.Prim (ms + 1 + 1) α) :
    SymG.G (ring (k' + 1)) (ms + 1 + 1) gl
        (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (CycEis.phz (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (ms + 1 + 1 + 1) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) α) M)
      = pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1))
          (pw (CycRing.cyc (ring (k' + 1)) (ms + 1 + 1 + 1)) (CycUnit.u (ring (k' + 1)) (ms + 1 + 1 + 1)) (1 * k 1)) (ms + 1 + 1 + 1) := by
  obtain ⟨h2, ht⟩ := t_even j ms t h' hpr hN hh
  obtain ⟨M', hM'⟩ := M_even ms h' k' e M hq hq2 hh hqn
  exact EisAlphaK1.eis_alpha_k1 j Mp ms t h' hM hpr g hg hℓ hN hh α iv hNα h0 k' hq e hQ M hqn hp s hs k hk gl hgl hc0
    M' hM' hprim h2 ht

end EisAlphaFin

#print axioms EisAlphaFin.odd_ne_even
#print axioms EisAlphaFin.parity
#print axioms EisAlphaFin.odd_mul
#print axioms EisAlphaFin.odd_pow
#print axioms EisAlphaFin.prime_odd
#print axioms EisAlphaFin.t_even
#print axioms EisAlphaFin.M_even
#print axioms EisAlphaFin.eis_alpha_fin

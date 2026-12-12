/-
  lang/Quint16 — T49, cycle 764 (ℓ = 5 symbol project, step 16): **√5 ∈ 𝔽_q for q ≡ 4 (mod 5), and the q ≡ 4 symbol form without
  hypotheses**.
    g5, g5_sq        g = ζ − ζ² − ζ³ + ζ⁴ = (−1, 0, −2, −2) has g² = 5 in K[ζ₅] (any K)
    g5_frob          q = 5m + 4:  g^q = g      (Quint3.frob5_4: ζ ↦ ζ⁴ fixes g)
    five_inv         5 · (m + 1) = 1 in 𝔽_q   (5(m + 1) = q + 1)
    q_odd            q = 5m + 4 prime ⇒ q − 1 = 2k
    five_pow         5^((q−1)/2) = 1           (g^(q−1) = (g²)^k, cancel g² = 5)
    sqrt5            ∃ s, s² = 5 in 𝔽_q        (Euler's criterion, NthPow.nth_crit)
    quint_sym_inert_full   for every prime q = 5m + 4 ≠ p there are h, s ∈ 𝔽_q (2h = 1, s² = 5) such that, over K = 𝔽_q[√D] with the
                     root u of Φ₅ of Quint15, ev_u ι ψ(q) = (J(u)² J(u²))^(m+1) (J(u) J(u⁴))^m
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.Quint15
import lang.NthPow
import lang.CubeHasse

namespace Quint16

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

section Gen
variable {R : Type} (K : CRing R)

def g5 : R × R × R × R := ((K.neg K.one), K.zero, (K.neg (K.add K.one K.one)), (K.neg (K.add K.one K.one)))
def five : R := (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)

theorem g5_sq : (Cyclo5.cyc5 K).mul (g5 K) (g5 K) = Quint2.sc5 K (five K) := by
  apply Prod.ext
  · show (K.add (K.add (K.mul (K.neg K.one) (K.neg K.one)) (K.neg (K.add (K.add (K.mul K.zero (K.neg (K.add K.one K.one))) (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one)))) (K.mul (K.neg (K.add K.one K.one)) K.zero)))) (K.add (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one))) (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one))))) = (K.add (K.add (K.add (K.add K.one K.one) K.one) K.one) K.one)
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) K.zero) (K.mul K.zero (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg (K.add K.one K.one))) (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one)))) (K.mul (K.neg (K.add K.one K.one)) K.zero)))) (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one)))) = K.zero
    lib_ring
  apply Prod.ext
  · show (K.add (K.add (K.add (K.mul (K.neg K.one) (K.neg (K.add K.one K.one))) (K.mul K.zero K.zero)) (K.mul (K.neg (K.add K.one K.one)) (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg (K.add K.one K.one))) (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one)))) (K.mul (K.neg (K.add K.one K.one)) K.zero)))) = K.zero
    lib_ring
  · show (K.add (K.add (K.add (K.add (K.mul (K.neg K.one) (K.neg (K.add K.one K.one))) (K.mul K.zero (K.neg (K.add K.one K.one)))) (K.mul (K.neg (K.add K.one K.one)) K.zero)) (K.mul (K.neg (K.add K.one K.one)) (K.neg K.one))) (K.neg (K.add (K.add (K.mul K.zero (K.neg (K.add K.one K.one))) (K.mul (K.neg (K.add K.one K.one)) (K.neg (K.add K.one K.one)))) (K.mul (K.neg (K.add K.one K.one)) K.zero)))) = K.zero
    lib_ring
end Gen

variable (m : Nat)

theorem g5_frob (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) : pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (g5 (ring (5 * m + 2 + 1))) (5 * m + 2 + 1 + 1) = g5 (ring (5 * m + 2 + 1)) := by
  unfold g5
  rw [Quint3.frob5_4 (5 * m + 2) hq m (by lib_nat)]
  apply Prod.ext
  · show ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).one) ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).zero)) = ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).one)
    lib_ring
  apply Prod.ext
  · show ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).zero) = (ring (5 * m + 2 + 1)).zero
    lib_ring
  apply Prod.ext
  · show ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).zero) ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one))) = ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one))
    lib_ring
  · show ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).zero) ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one))) = ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one))
    lib_ring

theorem five_inv : (ring (5 * m + 2 + 1)).mul (five (ring (5 * m + 2 + 1))) (nsm (ring (5 * m + 2 + 1)) (m + 1) (ring (5 * m + 2 + 1)).one) = (ring (5 * m + 2 + 1)).one := by
  rw [show five (ring (5 * m + 2 + 1)) = nsm (ring (5 * m + 2 + 1)) 5 (ring (5 * m + 2 + 1)).one by
        show _ = (ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).zero (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one; unfold five; lib_ring,
    ← CubeHasse.nsm_prod, show 5 * (m + 1) = (5 * m + 2 + 1 + 1) + 1 by lib_nat, nsm_add, char_p, nsm_one]
  lib_ring

theorem par : ∀ a : Nat, ∃ t, a = 2 * t ∨ a = 2 * t + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | a + 1 => by
    match par a with
    | ⟨t, Or.inl h⟩ => exact ⟨t, Or.inr (by rw [h])⟩
    | ⟨t, Or.inr h⟩ => exact ⟨t + 1, Or.inl (by rw [h]; lib_nat)⟩

theorem q_odd (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) : ∃ k, 5 * m + 2 + 1 = 2 * k := by
  match par m with
  | ⟨t, Or.inl h⟩ =>
    exfalso
    cases hq 2 ⟨5 * t + 2, by rw [h]; lib_nat⟩ with
    | inl e => exact Nat.noConfusion (Nat.succ.inj e)
    | inr e =>
      rw [h] at e
      exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e)).symm
  | ⟨t, Or.inr h⟩ => exact ⟨5 * t + 4, by rw [h]; lib_nat⟩

theorem five_pow (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) (k : Nat) (hk : 5 * m + 2 + 1 = 2 * k) : pw (ring (5 * m + 2 + 1)) (five (ring (5 * m + 2 + 1))) k = (ring (5 * m + 2 + 1)).one := by
  have hG := g5_frob m hq
  rw [show 5 * m + 2 + 1 + 1 = 2 * k + 1 by rw [hk]] at hG
  have h1 : (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (g5 (ring (5 * m + 2 + 1))) (2 * k)) (g5 (ring (5 * m + 2 + 1))) = g5 (ring (5 * m + 2 + 1)) := hG
  rw [← TwoPower.pwpow, show pw (Cyclo5.cyc5 (ring (5 * m + 2 + 1))) (g5 (ring (5 * m + 2 + 1))) 2 = (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (g5 (ring (5 * m + 2 + 1))) (g5 (ring (5 * m + 2 + 1))) from by
      show (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul ((Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).one (g5 (ring (5 * m + 2 + 1)))) (g5 (ring (5 * m + 2 + 1))) = _; rw [(Cyclo5.cyc5 (ring (5 * m + 2 + 1))).one_mul], g5_sq, Quint2.sc5_pow] at h1
  have h3 : (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (Quint2.sc5 (ring (5 * m + 2 + 1)) (pw (ring (5 * m + 2 + 1)) (five (ring (5 * m + 2 + 1))) k)) ((Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (g5 (ring (5 * m + 2 + 1))) (g5 (ring (5 * m + 2 + 1)))) = (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul (g5 (ring (5 * m + 2 + 1))) (g5 (ring (5 * m + 2 + 1))) := by
    rw [← (Cyclo5.cyc5 (ring (5 * m + 2 + 1))).mul_assoc, h1]
  rw [g5_sq, Quint2.sc5_mul] at h3
  have h4 : (ring (5 * m + 2 + 1)).mul (pw (ring (5 * m + 2 + 1)) (five (ring (5 * m + 2 + 1))) k) (five (ring (5 * m + 2 + 1))) = five (ring (5 * m + 2 + 1)) := congrArg (fun x => x.1) h3
  calc pw (ring (5 * m + 2 + 1)) (five (ring (5 * m + 2 + 1))) k = (ring (5 * m + 2 + 1)).mul ((ring (5 * m + 2 + 1)).mul (pw (ring (5 * m + 2 + 1)) (five (ring (5 * m + 2 + 1))) k) (five (ring (5 * m + 2 + 1)))) (nsm (ring (5 * m + 2 + 1)) (m + 1) (ring (5 * m + 2 + 1)).one) := by
        rw [(ring (5 * m + 2 + 1)).mul_assoc, five_inv]; lib_ring
    _ = (ring (5 * m + 2 + 1)).one := by rw [h4, five_inv]

theorem five_ne : five (ring (5 * m + 2 + 1)) ≠ (ring (5 * m + 2 + 1)).zero := fun e => PowerSum.one_ne_zero' (5 * m + 2) (by
  calc (ring (5 * m + 2 + 1)).one = (ring (5 * m + 2 + 1)).mul (five (ring (5 * m + 2 + 1))) (nsm (ring (5 * m + 2 + 1)) (m + 1) (ring (5 * m + 2 + 1)).one) := (five_inv m).symm
    _ = (ring (5 * m + 2 + 1)).mul (ring (5 * m + 2 + 1)).zero (nsm (ring (5 * m + 2 + 1)) (m + 1) (ring (5 * m + 2 + 1)).one) := by rw [e]
    _ = (ring (5 * m + 2 + 1)).zero := by lib_ring)

/-- **5 is a square mod every prime q ≡ 4 (mod 5).** -/
theorem sqrt5 (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) : ∃ s : Zp (5 * m + 2 + 1), (ring (5 * m + 2 + 1)).mul s s = five (ring (5 * m + 2 + 1)) := by
  match q_odd m hq with
  | ⟨k, hk⟩ =>
    match (NthPow.nth_crit (5 * m + 2) hq 2 k hk (five (ring (5 * m + 2 + 1))) (five_ne m)).mpr (five_pow m hq k hk) with
    | ⟨s, hs⟩ => exact ⟨s, by rw [← hs]; show _ = (ring (5 * m + 2 + 1)).mul ((ring (5 * m + 2 + 1)).mul (ring (5 * m + 2 + 1)).one s) s; rw [(ring (5 * m + 2 + 1)).one_mul]⟩

variable (n : Nat)

/-- **q ≡ 4 (mod 5) in symbol form, unconditionally**: over 𝔽_q[√D] with its root u of Φ₅ (Quint15). -/
theorem quint_sym_inert_full (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 2 + 1 + 1) → d = 1 ∨ d = 5 * m + 2 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero) :
    ∃ h s : Zp (5 * m + 2 + 1), ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add h h) ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).one)) = (ring (5 * m + 2 + 1)).zero ∧ ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).mul s s) ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one))) = (ring (5 * m + 2 + 1)).zero ∧
      Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (Quint15.uu (ring (5 * m + 2 + 1)) h s) (Quint14.map5 (Quint15.iota (ring (5 * m + 2 + 1))) (Quint6.psi n (ring (5 * m + 2 + 1)) w (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 2 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one)))
        = (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul (pw (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (Quint15.uu (ring (5 * m + 2 + 1)) h s) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (Quint15.uu (ring (5 * m + 2 + 1)) h s) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul (Quint15.uu (ring (5 * m + 2 + 1)) h s) (Quint15.uu (ring (5 * m + 2 + 1)) h s)) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (m + 1)) (pw (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (Quint15.uu (ring (5 * m + 2 + 1)) h s) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (Quint13.ev (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul ((Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)).mul (Quint15.uu (ring (5 * m + 2 + 1)) h s) (Quint15.uu (ring (5 * m + 2 + 1)) h s)) (Quint15.uu (ring (5 * m + 2 + 1)) h s)) (Quint15.uu (ring (5 * m + 2 + 1)) h s)) (Quint6.ph5 (Quad.quad (ring (5 * m + 2 + 1)) (Quint15.dd (ring (5 * m + 2 + 1)) h s)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) m) := by
  match q_odd m hq, sqrt5 m hq with
  | ⟨k, hk⟩, ⟨s, hs⟩ =>
    have e2 : ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add (nsm (ring (5 * m + 2 + 1)) (k + 1) (ring (5 * m + 2 + 1)).one) (nsm (ring (5 * m + 2 + 1)) (k + 1) (ring (5 * m + 2 + 1)).one)) ((ring (5 * m + 2 + 1)).neg (ring (5 * m + 2 + 1)).one)) = (ring (5 * m + 2 + 1)).zero := by
      rw [← nsm_add, show k + 1 + (k + 1) = (5 * m + 2 + 1 + 1) + 1 by rw [show 5 * m + 2 + 1 + 1 = 2 * k + 1 by rw [hk]]; lib_nat, nsm_add, char_p, nsm_one]
      lib_ring
    have e5 : ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).mul s s) ((ring (5 * m + 2 + 1)).neg ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add ((ring (5 * m + 2 + 1)).add (ring (5 * m + 2 + 1)).one (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one) (ring (5 * m + 2 + 1)).one))) = (ring (5 * m + 2 + 1)).zero := by rw [hs]; unfold five; lib_ring
    exact ⟨nsm (ring (5 * m + 2 + 1)) (k + 1) (ring (5 * m + 2 + 1)).one, s, e2, e5, Quint15.quint_sym_inert' n m hpr w hw1 hw5 hq hQ _ s e2 e5⟩

end Quint16

#print axioms Quint16.g5_sq
#print axioms Quint16.g5_frob
#print axioms Quint16.five_inv
#print axioms Quint16.par
#print axioms Quint16.q_odd
#print axioms Quint16.five_pow
#print axioms Quint16.five_ne
#print axioms Quint16.sqrt5
#print axioms Quint16.quint_sym_inert_full

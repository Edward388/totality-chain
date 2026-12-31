/-
  lib/ValMul.lean — T46 shared library, cycle 117: uniqueness and multiplicativity of valuations.

    pow_add'           q^(a+b) = q^a · q^b
    vp_unique          q prime, n = q^e · m, q ∤ m (n > 0) ⇒ e = vp q n
    vp_mul             q prime, a, b > 0 ⇒ vp q (a b) = vp q a + vp q b
    vp_pow_mul         vp q (q^k · m) = k  (q ∤ m)
  (Next step after LibVal; for the 2-adic and odd-prime local arguments of agent2 BSD.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Valuation
import lib.Burnside

namespace LibValMul
open LibMod LibPrimePow LibVal

theorem pow_add' (q a : Nat) : ∀ b, q ^ (a + b) = q ^ a * q ^ b
  | 0 => by show q ^ a = q ^ a * 1; lib_nat
  | b + 1 => by show q ^ (a + b) * q = q ^ a * (q ^ b * q); rw [pow_add' q a b]; lib_nat

/-- One direction: if e < e' then q ∣ m. -/
theorem lt_contra {q e e' m m' : Nat} (hq : 1 < q) (hm : ¬ q ∣ m) (h : q ^ e * m = q ^ e' * m') (hl : e < e') : False := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq
  obtain ⟨d, hd⟩ := LibNatSub.le_ex hl
  have hpe : 0 < q ^ e := pow_pos hq0 e
  have e2 : m * q ^ e = (q ^ d * q * m') * q ^ e := by
    rw [show m * q ^ e = q ^ e * m by lib_nat, h, hd, show e + 1 + d = e + (d + 1) by lib_nat, pow_add']
    show q ^ e * (q ^ d * q) * m' = _; lib_nat
  have e3 := LibBurnside.nat_cancel hpe _ _ e2
  exact hm ⟨q ^ d * m', by rw [e3]; lib_nat⟩

/-- **Uniqueness of the exponent.** -/
theorem exp_eq {q e e' m m' : Nat} (hq : 1 < q) (hm : ¬ q ∣ m) (hm' : ¬ q ∣ m') (h : q ^ e * m = q ^ e' * m') : e = e' := by
  cases Nat.lt_or_ge e e' with
  | inl hl => exact absurd hl (fun hl => lt_contra hq hm h hl)
  | inr hg =>
    cases Nat.lt_or_eq_of_le hg with
    | inl hl => exact absurd hl (fun hl => lt_contra hq hm' h.symm hl)
    | inr he => exact he.symm

theorem vp_unique {q n e m : Nat} (hq : 1 < q) (hn : 0 < n) (h : n = q ^ e * m) (hm : ¬ q ∣ m) : e = vp q n := by
  have ⟨s1, s2⟩ := vp_spec hq hn
  exact exp_eq hq hm s2 (h.symm.trans s1)

/-- **Multiplicativity.** -/
theorem vp_mul {q a b : Nat} (hq : Prime q) (ha : 0 < a) (hb : 0 < b) : vp q (a * b) = vp q a + vp q b := by
  have ⟨a1, a2⟩ := vp_spec hq.1 ha
  have ⟨b1, b2⟩ := vp_spec hq.1 hb
  have hab : 0 < a * b := LibOrd.pos_mul ha hb
  refine (vp_unique hq.1 hab (m := vpRest q a * vpRest q b) ?_ ?_).symm
  · conv => lhs; rw [a1, b1]
    rw [pow_add']; lib_nat
  · intro hd
    cases euclid hq hd with
    | inl h => exact a2 h
    | inr h => exact b2 h

theorem vp_pow_mul {q k m : Nat} (hq : 1 < q) (hm : ¬ q ∣ m) (hm0 : 0 < m) : vp q (q ^ k * m) = k := by
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq
  exact (vp_unique hq (LibOrd.pos_mul (pow_pos hq0 k) hm0) rfl hm).symm

example : vp 2 (96 * 40) = vp 2 96 + vp 2 40 := by decide

end LibValMul

#print axioms LibValMul.exp_eq
#print axioms LibValMul.vp_unique
#print axioms LibValMul.vp_mul
#print axioms LibValMul.vp_pow_mul

#print axioms LibValMul.pow_add'
#print axioms LibValMul.lt_contra

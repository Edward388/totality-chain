/-
  lang/LegMul — T43, cycle 35: the Legendre symbol is multiplicative (Boolean form).

  p = h + h + 1 prime, p ∤ a, p ∤ b, legB p a = true ⇔ a is a square mod p. Then
    mul_pow'      (a b)^h = a^h b^h                                 (Nat.mul_pow carries propext)
    leg_euler     legB p a = true ⇔ a^h ≡ 1   (Euler, QRChain.euler_iff)
    legB_mul      legB p (a b) = (legB p a == legB p b),  i.e. (ab/p) = (a/p)(b/p)
  With QuadPeriod, GaussSplit, TwoSupp: (a/p) is a product of characters of p mod 4q, mod 4, mod 8 over the prime
  factors of a — Artin reciprocity for every quadratic field ℚ(√a) (next cycle).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.QuadPeriod
import lang.PrimRoot

namespace LegMul

open FTAChain QRChain

theorem mul_pow' (a b : Nat) : ∀ n, (a * b) ^ n = a ^ n * b ^ n
  | 0 => rfl
  | n + 1 => by
    show (a * b) ^ n * (a * b) = (a ^ n * a) * (b ^ n * b)
    rw [mul_pow' a b n, mmid4]

theorem leg_euler (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) :
    legB (h + h + 1) a = true ↔ rem (h + h + 1) (a ^ h) = 1 :=
  ⟨fun t => (euler_iff h a hp ha).mpr ((legB_iff (h + h) a).mp t),
   fun e => (legB_iff (h + h) a).mpr ((euler_iff h a hp ha).mp e)⟩

theorem not_dv_mul (h a b : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) (hb : ¬ Dv (h + h + 1) b) :
    ¬ Dv (h + h + 1) (a * b) := fun hd => by
  have hp' : ∀ d, d ∣ h + h + 1 → d = 1 ∨ d = h + h + 1 := fun d hdv => hp.2 d (PrimRoot.dv_of_dvd hdv)
  cases LibGcd.euclid_prime hp' (PrimRoot.dvd_of_dv hd) with
  | inl h1 => exact ha (PrimRoot.dv_of_dvd h1)
  | inr h1 => exact hb (PrimRoot.dv_of_dvd h1)

theorem false_of_neg (h a : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a)
    (e : rem (h + h + 1) (a ^ h) = h + h) : legB (h + h + 1) a = false := by
  cases hl : legB (h + h + 1) a with
  | false => rfl
  | true =>
    exfalso
    have := (leg_euler h a hp ha).mp hl
    rw [e] at this
    exact par_one_ne h this

/-- **(ab/p) = (a/p)(b/p).** -/
theorem legB_mul (h a b : Nat) (hp : Pr (h + h + 1)) (ha : ¬ Dv (h + h + 1) a) (hb : ¬ Dv (h + h + 1) b) :
    legB (h + h + 1) (a * b) = (legB (h + h + 1) a == legB (h + h + 1) b) := by
  have hab := not_dv_mul h a b hp ha hb
  have h0 : 0 < h + h := Nat.lt_of_lt_of_le (h_pos h hp) (Nat.le_add_right h h)
  have r1 : rem (h + h + 1) 1 = 1 := rem_one (h + h) h0
  have rN : rem (h + h + 1) (h + h) = h + h := rem_of_lt (h + h) (h + h) (Nat.lt_succ_self _)
  have hpow : rem (h + h + 1) ((a * b) ^ h) = rem (h + h + 1) (rem (h + h + 1) (a ^ h) * rem (h + h + 1) (b ^ h)) := by
    rw [mul_pow']
    exact rem_mul_congr2 (h + h) _ _ _ _ (rem_idem (h + h) _).symm (rem_idem (h + h) _).symm
  cases euler_pm h a hp ha with
  | inl ea =>
    have la := (leg_euler h a hp ha).mpr ea
    cases euler_pm h b hp hb with
    | inl eb =>
      have lb := (leg_euler h b hp hb).mpr eb
      rw [la, lb, (leg_euler h _ hp hab).mpr (by rw [hpow, ea, eb]; exact r1)]
      rfl
    | inr eb =>
      have lb := false_of_neg h b hp hb eb
      rw [la, lb, false_of_neg h _ hp hab (by rw [hpow, ea, eb, Nat.one_mul]; exact rN)]
      rfl
  | inr ea =>
    have la := false_of_neg h a hp ha ea
    cases euler_pm h b hp hb with
    | inl eb =>
      have lb := (leg_euler h b hp hb).mpr eb
      rw [la, lb, false_of_neg h _ hp hab (by rw [hpow, ea, eb, Nat.mul_one]; exact rN)]
      rfl
    | inr eb =>
      have lb := false_of_neg h b hp hb eb
      rw [la, lb, (leg_euler h _ hp hab).mpr (by rw [hpow, ea, eb]; exact neg_sq' h hp)]
      rfl

end LegMul

#print axioms LegMul.mul_pow'
#print axioms LegMul.leg_euler
#print axioms LegMul.not_dv_mul
#print axioms LegMul.false_of_neg
#print axioms LegMul.legB_mul

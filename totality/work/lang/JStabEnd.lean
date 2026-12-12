/-
  lang/JStabEnd — T51 / G4 (b1) at all n, (sw2c) end game: for a j-stable M = O(g, h) + O(0, k) with −k̄ = c′ g
  and N(g k) = n²:  g k = −c̄′ N(g)  (gk_eq), and
    c̄′ = −c′ is impossible for n ≥ 1  (11 (c′₁ N g)² = n², Desc11),
    c̄′ = c′ gives g k = (±n, 0)         (a rational integer of absolute value n).
  The remaining step (c̄′ = ±c′, from gcd(c′, c̄′) and the other two witnesses) is in OPEN_LEMMAS (sw2c).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.JStab
import lang.Desc11
import lang.GaussEuclid

namespace JStabEnd

open Euc11 (en)
open HermRed (ml cj)
open JStab (neg)

theorem en_ml (x y : Int × Int) : en (ml x y) = en x * en y := by
  show ((x.1) * (y.1) - 3 * ((x.2) * (y.2))) * ((x.1) * (y.1) - 3 * ((x.2) * (y.2))) + ((x.1) * (y.1) - 3 * ((x.2) * (y.2))) * ((x.1) * (y.2) + (x.2) * (y.1) + (x.2) * (y.2)) + 3 * (((x.1) * (y.2) + (x.2) * (y.1) + (x.2) * (y.2)) * ((x.1) * (y.2) + (x.2) * (y.1) + (x.2) * (y.2))) = ((x.1) * (x.1) + (x.1) * (x.2) + 3 * ((x.2) * (x.2))) * ((y.1) * (y.1) + (y.1) * (y.2) + 3 * ((y.2) * (y.2)))
  lib_int

theorem en_neg (z : Int × Int) : en (neg z) = en z := by
  show (-(z.1)) * (-(z.1)) + (-(z.1)) * (-(z.2)) + 3 * ((-(z.2)) * (-(z.2))) = (z.1) * (z.1) + (z.1) * (z.2) + 3 * ((z.2) * (z.2))
  lib_int

theorem en_real (t : Int) : en (t, 0) = t * t := by
  show t * t + t * 0 + 3 * (0 * 0) = t * t
  lib_int

/-- **g k = −c̄′ N(g).** -/
theorem gk_eq (g k c' : Int × Int) (h3 : cj k = neg (ml c' g)) : ml g k = neg (ml (cj c') (en g, 0)) := by
  have hk : k = cj (neg (ml c' g)) := by rw [← h3]; exact (HermRed.cj_cj k).symm
  rw [hk]
  unfold en
  exact Prod.ext (show (g.1) * ((-((c'.1) * (g.1) - 3 * ((c'.2) * (g.2)))) + (-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2)))) - 3 * ((g.2) * (-(-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2))))) = -(((c'.1) + (c'.2)) * ((g.1) * (g.1) + (g.1) * (g.2) + 3 * ((g.2) * (g.2))) - 3 * ((-(c'.2)) * (0))) by lib_int) (show (g.1) * (-(-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2)))) + (g.2) * ((-((c'.1) * (g.1) - 3 * ((c'.2) * (g.2)))) + (-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2)))) + (g.2) * (-(-((c'.1) * (g.2) + (c'.2) * (g.1) + (c'.2) * (g.2)))) = -(((c'.1) + (c'.2)) * (0) + (-(c'.2)) * ((g.1) * (g.1) + (g.1) * (g.2) + 3 * ((g.2) * (g.2))) + (-(c'.2)) * (0)) by lib_int)

/-- x = −x ⇒ x = 0 on ℤ. -/
theorem self_neg (x : Int) (h : -x = x) : x = 0 := by
  cases x with
  | ofNat n =>
    match n, h with
    | 0, _ => rfl
    | n + 1, h => exact (Int.noConfusion h : False).elim
  | negSucc n => exact (Int.noConfusion h : False).elim

/-- a² = b² ⇒ a = b on ℕ. -/
theorem sq_inj (a b : Nat) (h : a * a = b * b) : a = b := by
  match Nat.lt_or_ge a b with
  | Or.inl hl =>
    have s : (a + 1) * (a + 1) ≤ b * b := Nat.mul_le_mul hl hl
    have e : (a + 1) * (a + 1) = (a * a + 2 * a) + 1 := by lib_nat
    rw [e, ← h] at s
    exact (Nat.not_succ_le_self (a * a) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (a * a) (2 * a)) 1) s)).elim
  | Or.inr hg =>
    match Nat.lt_or_eq_of_le hg with
    | Or.inr he => exact he.symm
    | Or.inl hl =>
      have s : (b + 1) * (b + 1) ≤ a * a := Nat.mul_le_mul hl hl
      have e : (b + 1) * (b + 1) = (b * b + 2 * b) + 1 := by lib_nat
      rw [e, h] at s
      exact (Nat.not_succ_le_self (b * b) (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right (b * b) (2 * b)) 1) s)).elim

/-- **c̄′ = −c′ is impossible.** -/
theorem end_neg (g k c' : Int × Int) (n : Nat) (h3 : cj k = neg (ml c' g)) (hc : cj c' = neg c')
    (hn : en (ml g k) = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)) : False := by
  have h1 : c'.1 + c'.2 = -c'.1 := congrArg Prod.fst hc
  have h2 : c'.2 = -c'.1 - c'.1 := by
    calc c'.2 = (c'.1 + c'.2) - c'.1 := by lib_int
      _ = -c'.1 - c'.1 := by rw [h1]
  have hc11 : en c' = 11 * (c'.1 * c'.1) := by
    unfold en; rw [h2]; lib_int
  rw [gk_eq g k c' h3, en_neg, en_ml, HermRed.en_cj, hc11, en_real] at hn
  have hI : Int.ofNat (11 * (Int.natAbs (c'.1 * en g) * Int.natAbs (c'.1 * en g))) = Int.ofNat ((n + 1) * (n + 1)) := by
    show 11 * Int.ofNat (Int.natAbs (c'.1 * en g) * Int.natAbs (c'.1 * en g)) = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int)
    rw [GaussEuclid.nas, ← hn]
    lib_int
  have hN := Int.ofNat.inj hI
  have s0 := Desc11.desc (n + 1) _ (n + 1) (Nat.le_refl _) hN
  rw [s0] at hN
  have e : (n + 1) * (n + 1) = (n * n + 2 * n) + 1 := by lib_nat
  rw [e] at hN
  exact Nat.not_succ_le_zero (n * n + 2 * n) (Nat.le_of_eq hN.symm)

/-- **c̄′ = c′ ⇒ g k = (±n, 0).** -/
theorem end_pos (g k c' : Int × Int) (n : Nat) (h3 : cj k = neg (ml c' g)) (hc : cj c' = c')
    (hn : en (ml g k) = (n : Int) * (n : Int)) : ml g k = ((n : Int), 0) ∨ ml g k = (-(n : Int), 0) := by
  have h2 : c'.2 = 0 := self_neg c'.2 (congrArg Prod.snd hc)
  have hgk : ml g k = (-(c'.1 * en g), 0) := by
    rw [gk_eq g k c' h3, hc]
    cases c' with
    | mk c1 c2 =>
      have h2' : c2 = 0 := h2
      subst h2'
      exact Prod.ext (show -(c1 * en g - 3 * (0 * 0)) = -(c1 * en g) by lib_int)
        (show -(c1 * 0 + 0 * en g + 0 * 0) = 0 by lib_int)
  rw [hgk, en_real] at hn
  have hI : Int.ofNat (Int.natAbs (-(c'.1 * en g)) * Int.natAbs (-(c'.1 * en g))) = Int.ofNat (n * n) := by
    rw [GaussEuclid.nas]; exact hn
  have ha : Int.natAbs (-(c'.1 * en g)) = n := sq_inj _ _ (Int.ofNat.inj hI)
  rw [hgk]
  cases Euc11.sgn (-(c'.1 * en g)) with
  | inl hp => rw [ha] at hp; rw [hp]; exact Or.inl rfl
  | inr hm => rw [ha] at hm; rw [hm]; exact Or.inr rfl

end JStabEnd

#print axioms JStabEnd.en_ml
#print axioms JStabEnd.en_neg
#print axioms JStabEnd.en_real
#print axioms JStabEnd.gk_eq
#print axioms JStabEnd.self_neg
#print axioms JStabEnd.sq_inj
#print axioms JStabEnd.end_neg
#print axioms JStabEnd.end_pos

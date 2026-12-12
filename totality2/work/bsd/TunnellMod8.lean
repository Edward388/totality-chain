/-
  bsd/TunnellMod8.lean — T39 cycle 132: Tunnell's counts vanish for every odd n ≡ 5, 7 (mod 8).

  Lean 4 core plus bsd/Tunnell (cnt, tA, tB), bsd/Mod16 (Z16, r16). x² + 2y² + 8z² and x² + 2y² + 32z² never
  take a value ≡ 5, 7 (mod 8) (a residue table mod 16), so for every odd n ≡ 5, 7 (mod 8), and every even n = 2m with m ≡ 3 (mod 4) (forms x² + 4y² + 8z², x² + 4y² + 32z²),
      A(n) = B(n) = 0,  hence  A(n) = 2B(n)
  — Tunnell's condition holds (as the root number −1 of E_n predicts; these n are expected congruent).
-/
import bsd.Tunnell
import bsd.Mod16

namespace TunnellMod8
open Mod16 Tunnell

def bad : Z16 → Bool
  | Z16.r0 => false | Z16.r1 => false | Z16.r2 => false | Z16.r3 => false
  | Z16.r4 => false | Z16.r5 => true | Z16.r6 => false | Z16.r7 => true
  | Z16.r8 => false | Z16.r9 => false | Z16.r10 => false | Z16.r11 => false
  | Z16.r12 => false | Z16.r13 => true | Z16.r14 => false | Z16.r15 => true

theorem ite_no {α : Type} (c : Prop) [d : Decidable c] (x y : α) (h : ¬ c) : (if c then x else y) = y := by
  cases d with
  | isFalse _ => rfl
  | isTrue hc => exact absurd hc h

set_option maxHeartbeats 0 in
theorem form_tbl (c : Z16) (hc : c = Z16.r8 ∨ c = Z16.r0) (x y z : Z16) :
    bad (((x.mul x).add (Z16.r2.mul (y.mul y))).add (c.mul (z.mul z))) = false := by
  cases hc with
  | inl h => subst h; cases x <;> cases y <;> cases z <;> rfl
  | inr h => subst h; cases x <;> cases y <;> cases z <;> rfl

theorem never (n x y z c : Nat) (hc : r16 c = Z16.r8 ∨ r16 c = Z16.r0) (hn : bad (r16 n) = true) :
    x * x + 2 * (y * y) + c * (z * z) ≠ n := by
  intro e
  have k := congrArg r16 e
  rw [r16_add, r16_add, r16_mul, r16_mul, r16_mul, r16_mul, r16_mul] at k
  have t := form_tbl (r16 c) hc (r16 x) (r16 y) (r16 z)
  rw [show Z16.r2 = r16 2 from rfl, k, hn] at t
  exact Bool.noConfusion t

theorem foldl_const {α : Type} (g : Nat → α → Nat) (h : ∀ s a, g s a = s) :
    ∀ (l : List α) (s : Nat), l.foldl g s = s
  | [], _ => rfl
  | a :: l, s => by show l.foldl g (g s a) = s; rw [h s a]; exact foldl_const g h l s

theorem cnt_zero (n b c : Nat) (hb : b = 2) (hc : r16 c = Z16.r8 ∨ r16 c = Z16.r0) (hn : bad (r16 n) = true) :
    cnt n b c = 0 := by
  subst hb
  unfold cnt
  apply foldl_const; intro s x
  apply foldl_const; intro s y
  apply foldl_const; intro s z
  exact ite_no _ _ _ (never n x y z c hc hn)

/-- **A(n) = 2B(n) = 0** for odd n ≡ 5, 7 (mod 8). -/
theorem a_eq_2b (n : Nat) (hodd : n % 2 = 1) (hn : bad (r16 n) = true) : tA n = 2 * tB n := by
  unfold tA tB
  rw [ite_eq_left hodd, ite_eq_left hodd, cnt_zero n 2 8 rfl (Or.inl rfl) hn, cnt_zero n 2 32 rfl (Or.inr rfl) hn]

def bad4 : Z16 → Bool
  | Z16.r0 => false | Z16.r1 => false | Z16.r2 => false | Z16.r3 => true
  | Z16.r4 => false | Z16.r5 => false | Z16.r6 => false | Z16.r7 => true
  | Z16.r8 => false | Z16.r9 => false | Z16.r10 => false | Z16.r11 => true
  | Z16.r12 => false | Z16.r13 => false | Z16.r14 => false | Z16.r15 => true

set_option maxHeartbeats 0 in
theorem form_tbl4 (c : Z16) (hc : c = Z16.r8 ∨ c = Z16.r0) (x y z : Z16) :
    bad4 (((x.mul x).add (Z16.r4.mul (y.mul y))).add (c.mul (z.mul z))) = false := by
  cases hc with
  | inl h => subst h; cases x <;> cases y <;> cases z <;> rfl
  | inr h => subst h; cases x <;> cases y <;> cases z <;> rfl

theorem never4 (m x y z c : Nat) (hc : r16 c = Z16.r8 ∨ r16 c = Z16.r0) (hm : bad4 (r16 m) = true) :
    x * x + 4 * (y * y) + c * (z * z) ≠ m := by
  intro e
  have k := congrArg r16 e
  rw [r16_add, r16_add, r16_mul, r16_mul, r16_mul, r16_mul, r16_mul] at k
  have t := form_tbl4 (r16 c) hc (r16 x) (r16 y) (r16 z)
  rw [show Z16.r4 = r16 4 from rfl, k, hm] at t
  exact Bool.noConfusion t

theorem cnt_zero4 (m c : Nat) (hc : r16 c = Z16.r8 ∨ r16 c = Z16.r0) (hm : bad4 (r16 m) = true) :
    cnt m 4 c = 0 := by
  unfold cnt
  apply foldl_const; intro s x
  apply foldl_const; intro s y
  apply foldl_const; intro s z
  exact ite_no _ _ _ (never4 m x y z c hc hm)

/-- **A(n) = 2B(n) = 0** for even n = 2m with m ≡ 3 (mod 4)  (n ≡ 6 mod 8). -/
theorem a_eq_2b_even (n : Nat) (hev : ¬ n % 2 = 1) (hm : bad4 (r16 (n / 2)) = true) : tA n = 2 * tB n := by
  unfold tA tB
  rw [ite_no _ _ _ hev, ite_no _ _ _ hev, cnt_zero4 (n / 2) 8 (Or.inl rfl) hm, cnt_zero4 (n / 2) 32 (Or.inr rfl) hm]

end TunnellMod8

#print axioms TunnellMod8.form_tbl
#print axioms TunnellMod8.never
#print axioms TunnellMod8.foldl_const
#print axioms TunnellMod8.cnt_zero
#print axioms TunnellMod8.a_eq_2b
#print axioms TunnellMod8.form_tbl4
#print axioms TunnellMod8.never4
#print axioms TunnellMod8.cnt_zero4
#print axioms TunnellMod8.a_eq_2b_even

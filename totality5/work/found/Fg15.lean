/-
  T185 (Fagin: NP = ESO), part 15. found/Fg15 — base-n numerals of digit
  lists: the value is injective on digit lists of equal length; the value
  of a list with a digit appended; all-zero lists are exactly those of
  value 0.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Fg14

namespace Found

namespace Fg

open Gt

theorem addMulR (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.left_distrib, Nat.mul_comm c a, Nat.mul_comm c b]

theorem mulAssoc (a b : Nat) : (c : Nat) → a * b * c = a * (b * c)
  | 0 => by rw [Nat.mul_zero, Nat.mul_zero, Nat.mul_zero]
  | c + 1 => by rw [Nat.mul_succ, Nat.mul_succ, Nat.left_distrib, mulAssoc a b c]

theorem addLeftCancel : (a : Nat) → ∀ {b c : Nat}, a + b = a + c → b = c
  | 0, b, c, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact addLeftCancel a (Nat.succ.inj h)

variable (n : Nat)

theorem lt_mul_pow {a b k : Nat} (ha : a < b) (r : Nat) (hr : r < n ^ k) : a * n ^ k + r < b * n ^ k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha)

/-- equal values of equal-length digit lists -/
theorem num_inj : (l l' : List Nat) → lenG l = lenG l' → DigitsLt n l → DigitsLt n l' → num n l = num n l' → l = l'
  | [], [], _, _, _, _ => rfl
  | a :: as, b :: bs, hl, ⟨ha, hs⟩, ⟨hb, ht⟩, he => by
    have hl' : lenG as = lenG bs := Nat.succ.inj hl
    have e : a * n ^ lenG as + num n as = b * n ^ lenG as + num n bs := by
      have q : a * n ^ lenG as + num n as = b * n ^ lenG bs + num n bs := he
      rw [← hl'] at q; exact q
    have hab : a = b := match Nat.lt_or_ge a b with
      | .inl h => absurd e (Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_mul_pow n h _ (num_lt n as hs)) (Nat.le_add_right _ _)))
      | .inr h => match Nat.lt_or_ge b a with
        | .inl h' => absurd e.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (lt_mul_pow n h' _
            (by rw [hl']; exact num_lt n bs ht)) (Nat.le_add_right _ _)))
        | .inr h' => Nat.le_antisymm h' h
    subst hab
    have e2 : num n as = num n bs := addLeftCancel _ e
    rw [num_inj as bs hl' hs ht e2]
  | [], _ :: _, hl, _, _, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _, _, _ => Nat.noConfusion hl

theorem num_app1 : (p : List Nat) → (x : Nat) → num n (appG p [x]) = num n p * n + x
  | [], x => by show x * n ^ 0 + 0 = 0 * n + x; rw [Nat.pow_zero, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  | a :: p, x => by
    show a * n ^ lenG (appG p [x]) + num n (appG p [x]) = (a * n ^ lenG p + num n p) * n + x
    rw [len_appG, num_app1 p x, addMulR, mulAssoc, ← Nat.pow_succ, Nat.add_assoc]
    rfl

theorem digits_app {p : List Nat} {x : Nat} (hp : DigitsLt n p) (hx : x < n) : DigitsLt n (appG p [x]) := by
  induction p with
  | nil => exact ⟨hx, trivial⟩
  | cons a p ih => exact ⟨hp.1, ih hp.2⟩

theorem num_zero_iff (hn : 1 ≤ n) (l : List Nat) (hl : DigitsLt n l) : num n l = 0 ↔ l = replG 0 (lenG l) :=
  ⟨fun h => num_inj n l _ (len_replG 0 _).symm hl (digits_zero n hn _) (h.trans (num_zero n _).symm),
   fun h => by rw [h, num_zero]⟩

end Fg

end Found

#print axioms Found.Fg.num_inj
#print axioms Found.Fg.num_app1
#print axioms Found.Fg.num_zero_iff
#print axioms Found.Fg.addMulR
#print axioms Found.Fg.mulAssoc
#print axioms Found.Fg.addLeftCancel
#print axioms Found.Fg.lt_mul_pow
#print axioms Found.Fg.digits_app

/-
  bsd/Reflect.lean — T39 cycle 62: the reflection count (piece 2 of a_p = 0 at p ≡ 3 mod 4).

  Lean 4 core plus FrobChain (sumTo) and lib/Semi (lib_nat). Pairing a ↔ p − a on {1, …, p − 1}:
    sum_shift   Σ_{x<n+1} g x = g 0 + Σ_{x<n} g (x+1)
    pair_sums   (x + y + 1 = n ⇒ f x + g y = 2)  ⇒  Σ_{x<n} f + Σ_{x<n} g = 2n
    pair_count  G 0 = 1 and (a + b = n + 1, a, b > 0 ⇒ G a + G b = 2)  ⇒  Σ_{x<n+1} G x = n + 1
  With leg_pair (Supersingular) for G(x) = legV(f(x)), f odd (f(−x) = −f(x)): Σ_x legV(f(x)) = p.
-/
import FrobChain
import lib.Semi

namespace Reflect
open FrobChain

theorem sum_shift (g : Nat → Nat) : ∀ n, sumTo (n + 1) g = g 0 + sumTo n (fun x => g (x + 1))
  | 0 => by show 0 + g 0 = g 0 + 0; rw [Nat.zero_add, Nat.add_zero]
  | n + 1 => by
    show sumTo (n + 1) g + g (n + 1) = g 0 + (sumTo n (fun x => g (x + 1)) + g (n + 1))
    rw [sum_shift g n, Nat.add_assoc]

theorem pair_sums : ∀ (n : Nat) (f g : Nat → Nat), (∀ x y, x + y + 1 = n → f x + g y = 2) →
    sumTo n f + sumTo n g = 2 * n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [sum_shift g n]
    show (sumTo n f + f n) + (g 0 + sumTo n (fun x => g (x + 1))) = 2 * (n + 1)
    have ih := pair_sums n f (fun x => g (x + 1)) (fun x y e => h x (y + 1) (by rw [← e]; lib_nat))
    have e0 := h n 0 rfl
    have r : (sumTo n f + f n) + (g 0 + sumTo n (fun x => g (x + 1)))
        = (sumTo n f + sumTo n (fun x => g (x + 1))) + (f n + g 0) := by
      generalize sumTo n f = A; generalize sumTo n (fun x => g (x + 1)) = B
      generalize f n = C; generalize g 0 = D; lib_nat
    rw [r, ih, e0]; lib_nat

theorem double_cancel (a b : Nat) (h : a + a = b + b) : a = b := by
  have e : 2 * a = 2 * b := by
    have l : 2 * a = a + a := by lib_nat
    have r : 2 * b = b + b := by lib_nat
    rw [l, r, h]
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) e

/-- **Pairing count**: Σ_{x<n+1} G x = n + 1. -/
theorem pair_count (n : Nat) (G : Nat → Nat) (h0 : G 0 = 1)
    (hp : ∀ a b, a + b = n + 1 → 0 < a → 0 < b → G a + G b = 2) :
    sumTo (n + 1) G = n + 1 := by
  rw [sum_shift G n, h0]
  have s := pair_sums n (fun x => G (x + 1)) (fun x => G (x + 1))
    (fun x y e => hp (x + 1) (y + 1) (by rw [← e]; lib_nat) (Nat.zero_lt_succ x) (Nat.zero_lt_succ y))
  have t : sumTo n (fun x => G (x + 1)) = n := double_cancel _ _ (by rw [s]; lib_nat)
  rw [t]; lib_nat

end Reflect

#print axioms Reflect.sum_shift
#print axioms Reflect.pair_sums
#print axioms Reflect.double_cancel
#print axioms Reflect.pair_count

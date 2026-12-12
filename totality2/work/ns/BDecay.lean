/-
  ns/BDecay.lean — T37 cycle 767 (goal G478): the good-time midpoint bounds of GoodState decay exactly by 4 per
  shell: B(n+1) = 4·B(n+2), hence 4ⁿ·B(n+1) = B(1).

  Lean 4 core plus ns/GoodState (X, Bf), ns/GoodModesQ (mul_ne, cast_succ_ne, pw_ne), lib/RingTac.
    inv_unique   x·y = 1, x·z = 1 ⇒ y = z
    x_succ       X(n+1) = X(n)·4
    b_step       4·B(n+2) = B(n+1)
    b_pow        4ⁿ·B(n+1) = B(1)
-/
import ns.GoodState

namespace BDecay
open DetChain NSChain DyadicSmallGlobal LibRing RatModel GoodModesQ GoodState

section Gen
variable {R : Type} (K : CRing R)

theorem inv_unique (x y z : R) (hy : K.mul x y = K.one) (hz : K.mul x z = K.one) : y = z := by
  have : y = K.mul (K.mul x z) y := by rw [hz]; lib_ring
  rw [this, show K.mul (K.mul x z) y = K.mul (K.mul x y) z by lib_ring, hy]; lib_ring

theorem x_succ (h : R) (T n : Nat) : X K h T (n + 1) = K.mul (X K h T n) (castN K 4) := by
  unfold X
  show K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (K.mul (P4 K (n + 1)) (castN K 4))))
    = K.mul (K.mul (castN K (T + 1)) (K.mul h (K.mul (castN K 3) (P4 K (n + 1))))) (castN K 4)
  lib_ring

theorem b_step (O : OrdR K) (inv : R → R) (mul_inv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)
    (h10 : K.one ≠ K.zero) (E h : R) (hh0 : h ≠ K.zero) (T n : Nat) :
    K.mul (castN K 4) (Bf K inv E h T (n + 2)) = Bf K inv E h T (n + 1) := by
  have hX0 : ∀ i, X K h T i ≠ K.zero := fun i =>
    mul_ne K O _ _ (cast_succ_ne K O h10 T) (mul_ne K O _ _ hh0 (mul_ne K O _ _ (cast_succ_ne K O h10 2)
      (pw_ne K O h10 _ (cast_succ_ne K O h10 3) (i + 1))))
  show K.mul (castN K 4) (K.mul E (inv (X K h T (n + 1)))) = K.mul E (inv (X K h T n))
  have h1 := mul_inv _ (hX0 (n + 1))
  rw [x_succ] at h1
  have h2 : K.mul (X K h T n) (K.mul (castN K 4) (inv (K.mul (X K h T n) (castN K 4)))) = K.one := by
    rw [← h1]; lib_ring
  have e := inv_unique K _ _ _ h2 (mul_inv _ (hX0 n))
  rw [x_succ, ← e]; lib_ring

theorem b_pow (O : OrdR K) (inv : R → R) (mul_inv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)
    (h10 : K.one ≠ K.zero) (E h : R) (hh0 : h ≠ K.zero) (T : Nat) :
    ∀ n, K.mul (P4 K n) (Bf K inv E h T (n + 1)) = Bf K inv E h T 1
  | 0 => by show K.mul K.one (Bf K inv E h T 1) = Bf K inv E h T 1; lib_ring
  | n + 1 => by
    have ih := b_pow O inv mul_inv h10 E h hh0 T n
    show K.mul (K.mul (P4 K n) (castN K 4)) (Bf K inv E h T (n + 2)) = Bf K inv E h T 1
    rw [show K.mul (K.mul (P4 K n) (castN K 4)) (Bf K inv E h T (n + 2))
        = K.mul (P4 K n) (K.mul (castN K 4) (Bf K inv E h T (n + 2))) by lib_ring,
      b_step K O inv mul_inv h10 E h hh0 T n, ih]

end Gen

end BDecay

#print axioms BDecay.inv_unique
#print axioms BDecay.x_succ
#print axioms BDecay.b_step
#print axioms BDecay.b_pow

/-
  T330 piece 453. found/Pnp453 -- a geometric sum for the region count (route W, algorithmic side:
  the sum over path lengths in the analysis of Impagliazzo, Matthews and Paturi 2012, Lemma 3.3).

  If the regions with paths of length s number N s and N s * 2^s <= M for every s <= l (this
  follows from Pnp450.region_ratio when 2 * 16 w l <= d and the mask count is bounded by one B for
  all s <= l), then
      (N 0 + ... + N l) * 2^l + M <= M * 2^(l+1)                     (geom_sum),
  so the total is below 2 M (geom_total). A reduction from the ratio form: if X * d^s <= M * A^s
  with A >= 1 and 2 A <= d, then X * 2^s <= M (ratio_half).
    * sumTo, add_le_cancel, geom_sum, geom_total, pow_mul_le, ratio_half.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp452
import lib.Semi

namespace Found.Pnp453

open Found.Pnp442 (pow_mono' one_le_pow)
open Found.Pnp374 (mul_pow')

def sumTo (N : Nat -> Nat) : Nat -> Nat
  | 0 => N 0
  | l + 1 => sumTo N l + N (l + 1)

theorem add_le_cancel : forall (c a b : Nat), a + c <= b + c -> a <= b
  | 0, _, _, h => h
  | c + 1, a, b, h => add_le_cancel c a b (Nat.le_of_succ_le_succ h)

theorem geom_sum (N : Nat -> Nat) (M : Nat) : forall l : Nat, (forall s, s <= l -> N s * 2 ^ s <= M) ->
    sumTo N l * 2 ^ l + M <= M * 2 ^ (l + 1)
  | 0, h => by
    have h0 := h 0 (Nat.le_refl 0)
    show N 0 * 1 + M <= M * (1 * 2)
    have e1 : N 0 * 1 + M = N 0 + M := by lib_nat
    have e2 : M * (1 * 2) = M + M := by lib_nat
    rw [e1, e2]
    have h0' : N 0 * 1 <= M := h0
    rw [Nat.mul_one] at h0'
    exact Nat.add_le_add_right h0' M
  | l + 1, h => by
    have ih := geom_sum N M l (fun s hs => h s (Nat.le_succ_of_le hs))
    have hn := h (l + 1) (Nat.le_refl _)
    have d2 := Nat.mul_le_mul_right 2 ih
    have sum := Nat.add_le_add d2 hn
    have e1 : (sumTo N l * 2 ^ l + M) * 2 + N (l + 1) * 2 ^ (l + 1) =
        (sumTo N l + N (l + 1)) * 2 ^ (l + 1) + M + M := by
      rw [Nat.pow_succ]
      lib_nat
    have e2 : M * 2 ^ (l + 1) * 2 + M = M * 2 ^ (l + 1 + 1) + M := by
      rw [Nat.pow_succ 2 (l + 1)]
      lib_nat
    rw [e1, e2] at sum
    exact add_le_cancel M _ _ sum

theorem geom_total (N : Nat -> Nat) (M l : Nat) (h : forall s, s <= l -> N s * 2 ^ s <= M) :
    sumTo N l <= 2 * M := by
  have g := geom_sum N M l h
  have h1 : sumTo N l * 2 ^ l <= M * 2 ^ (l + 1) := Nat.le_trans (Nat.le_add_right _ M) g
  have e : M * 2 ^ (l + 1) = (2 * M) * 2 ^ l := by rw [Nat.pow_succ]; lib_nat
  rw [e] at h1
  exact Found.Pnp101.cancel_r (one_le_pow 2 (Nat.le_succ 1) l) h1

theorem pow_mul_le (A d : Nat) (h : 2 * A <= d) (s : Nat) : 2 ^ s * A ^ s <= d ^ s := by
    rw [← mul_pow']
    exact pow_mono' _ _ h s

/-- From the ratio form to the halving form. -/
theorem ratio_half (X M A d s : Nat) (hA : 1 <= A) (h2 : 2 * A <= d) (h : X * d ^ s <= M * A ^ s) :
    X * 2 ^ s <= M := by
  have h1 : X * (2 ^ s * A ^ s) <= X * d ^ s := Nat.mul_le_mul_left X (pow_mul_le A d h2 s)
  have h3 : (X * 2 ^ s) * A ^ s <= M * A ^ s := by
    have e : X * (2 ^ s * A ^ s) = (X * 2 ^ s) * A ^ s := by lib_nat
    rw [e] at h1; exact Nat.le_trans h1 h
  exact Found.Pnp101.cancel_r (one_le_pow A hA s) h3

end Found.Pnp453

#print axioms Found.Pnp453.add_le_cancel
#print axioms Found.Pnp453.geom_sum
#print axioms Found.Pnp453.geom_total
#print axioms Found.Pnp453.pow_mul_le
#print axioms Found.Pnp453.ratio_half

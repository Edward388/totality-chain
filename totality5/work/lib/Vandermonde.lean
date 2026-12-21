/-
  lib/Vandermonde.lean — T46 shared library, cycle 231: Vandermonde's identity.

    conv f g k     Σ_{i ≤ k} f(i) g(k − i)   (subtraction-free recursion: f(0) g(k+1) + conv (f ∘ succ) g k)
    conv_add, conv_ext, conv_shift, conv_zero_left    basic properties of convolution
    conv_sum       conv f g k = Σ_{i < k+1} f(i) g(k − i)       (as a LibSum sum)
    vandermonde    conv (C m) (C n) k = C(m + n, k)
    central_sq     conv (C n) (C n) n = C(2n, n)
  Lean 4 core only, no axioms.
-/
import lib.Binom

namespace LibVandermonde
open LibBinom LibSum LibSemi

def conv (f g : Nat → Nat) : Nat → Nat
  | 0 => f 0 * g 0
  | k + 1 => f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k

theorem conv_ext (g : Nat → Nat) : ∀ k (f f' : Nat → Nat), (∀ i, f i = f' i) → conv f g k = conv f' g k
  | 0, f, f', h => by show f 0 * g 0 = f' 0 * g 0; rw [h 0]
  | k + 1, f, f', h => by
    show f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k = f' 0 * g (k + 1) + conv (fun i => f' (i + 1)) g k
    rw [h 0, conv_ext g k _ _ (fun i => h (i + 1))]

theorem conv_add (g : Nat → Nat) : ∀ k (f f' : Nat → Nat),
    conv (fun i => f i + f' i) g k = conv f g k + conv f' g k
  | 0, f, f' => by show (f 0 + f' 0) * g 0 = f 0 * g 0 + f' 0 * g 0; lib_nat
  | k + 1, f, f' => by
    show (f 0 + f' 0) * g (k + 1) + conv (fun i => f (i + 1) + f' (i + 1)) g k
      = (f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k) + (f' 0 * g (k + 1) + conv (fun i => f' (i + 1)) g k)
    rw [conv_add g k (fun i => f (i + 1)) (fun i => f' (i + 1))]
    generalize conv (fun i => f (i + 1)) g k = A
    generalize conv (fun i => f' (i + 1)) g k = B
    lib_nat

theorem conv_zero_left (g : Nat → Nat) : ∀ k (f : Nat → Nat), (∀ i, f i = 0) → conv f g k = 0
  | 0, f, h => by show f 0 * g 0 = 0; rw [h 0]; exact Nat.zero_mul _
  | k + 1, f, h => by
    show f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k = 0
    rw [h 0, conv_zero_left g k _ (fun i => h (i + 1))]; lib_nat

/-- f shifted by one: shift f 0 = 0, shift f (i+1) = f i. -/
def shift (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => f i

theorem conv_shift (f g : Nat → Nat) (k : Nat) : conv (shift f) g (k + 1) = conv f g k := by
  show 0 * g (k + 1) + conv (fun i => shift f (i + 1)) g k = conv f g k
  rw [conv_ext g k (fun i => shift f (i + 1)) f (fun _ => rfl)]; lib_nat

theorem conv_sum (f g : Nat → Nat) : ∀ k, conv f g k = sum natS (fun i => f i * g (k - i)) (rng (k + 1))
  | 0 => rfl
  | k + 1 => by
    show f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k = sum natS (fun i => f i * g (k + 1 - i)) (rng (k + 1 + 1))
    rw [conv_sum (fun i => f (i + 1)) g k]
    have e : rng (k + 1 + 1) = rng 1 ++ (rng (k + 1)).map (fun i => 1 + i) := by
      rw [show k + 1 + 1 = 1 + (k + 1) by lib_nat]; exact rng_add 1 (k + 1)
    rw [e, sum_append natS, sum_map natS]
    have e' : ∀ i, f (1 + i) * g (k + 1 - (1 + i)) = f (i + 1) * g (k - i) := fun i => by
      rw [show 1 + i = i + 1 by lib_nat, Nat.succ_sub_succ]
    rw [sum_ext natS (fun i => f (1 + i) * g (k + 1 - (1 + i))) _ e']
    rfl

/-- **Vandermonde.** Σ_{i ≤ k} C(m, i) C(n, k − i) = C(m + n, k). -/
theorem vandermonde (n : Nat) : ∀ m k, conv (C m) (C n) k = C (m + n) k
  | 0, k => by
    cases k with
    | zero => show C 0 0 * C n 0 = C (0 + n) 0; rw [C_zero_right, C_zero_right, C_zero_right]
    | succ k =>
      show C 0 0 * C n (k + 1) + conv (fun i => C 0 (i + 1)) (C n) k = C (0 + n) (k + 1)
      rw [conv_zero_left (C n) k (fun i => C 0 (i + 1)) (fun _ => rfl), show 0 + n = n by lib_nat]
      show 1 * C n (k + 1) + 0 = C n (k + 1); lib_nat
  | m + 1, 0 => by
    show C (m + 1) 0 * C n 0 = C (m + 1 + n) 0; rw [C_zero_right, C_zero_right, C_zero_right]
  | m + 1, k + 1 => by
    have hC : ∀ i, C (m + 1) i = shift (C m) i + C m i := fun i => by
      cases i with
      | zero => show C (m + 1) 0 = 0 + C m 0; rw [C_zero_right, C_zero_right]
      | succ i => show C m i + C m (i + 1) = C m i + C m (i + 1); rfl
    rw [conv_ext (C n) (k + 1) _ _ hC, conv_add, conv_shift, vandermonde n m k, vandermonde n m (k + 1),
      show m + 1 + n = (m + n) + 1 by lib_nat]
    rfl

theorem central_sq (n : Nat) : conv (C n) (C n) n = C (2 * n) n := by
  rw [vandermonde n n n, show n + n = 2 * n by lib_nat]

end LibVandermonde

#print axioms LibVandermonde.conv_ext
#print axioms LibVandermonde.conv_add
#print axioms LibVandermonde.conv_zero_left
#print axioms LibVandermonde.conv_shift
#print axioms LibVandermonde.conv_sum
#print axioms LibVandermonde.vandermonde
#print axioms LibVandermonde.central_sq

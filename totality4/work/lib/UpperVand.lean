/-
  lib/UpperVand.lean — T46 shared library (G1374 piece): upper Chu–Vandermonde in Nat.

    hockey0     Σ_(i ≤ n) C(b+i, i) = C(b+1+n, n)
    upper_vand  Σ_(i ≤ n) C(a+i, i) C(b+n−i, n−i) = C(a+b+1+n, n)
    lin_conv    Σ_(i ≤ n) (i+1)(n+1−i) = C(n+3, n)     (weights of the r = 2 self-convolution)
    conv_ext_right   pointwise-equal right factors give equal convolutions
  Convolution is LibVandermonde.conv. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Vandermonde

namespace LibUpperVand
open LibBinom LibVandermonde

/-- u a i = C(a+i, i). -/
def u (a i : Nat) : Nat := C (a + i) i

theorem C_self : ∀ n, C n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [pascal, C_self n, show C n (n + 1) = 0 from C_gt n 0]

theorem u_zero (a : Nat) : u a 0 = 1 := C_zero_right (a + 0)

theorem u0 : ∀ i, u 0 i = 1
  | i => by unfold u; rw [Nat.zero_add]; exact C_self i

theorem u_succ (a : Nat) : ∀ i, u (a + 1) i = u a i + shift (u (a + 1)) i
  | 0 => by rw [u_zero, u_zero]; rfl
  | j + 1 => by
    show C (a + 1 + (j + 1)) (j + 1) = C (a + (j + 1)) (j + 1) + C (a + 1 + j) j
    rw [show a + 1 + (j + 1) = (a + 1 + j) + 1 by lib_nat, pascal, show a + (j + 1) = a + 1 + j by lib_nat, Nat.add_comm (C (a + 1 + j) j)]

theorem hockey0 (b : Nat) : ∀ n, conv (u 0) (u b) n = C (b + 1 + n) n
  | 0 => by show u 0 0 * u b 0 = C (b + 1 + 0) 0; rw [u_zero, u_zero, C_zero_right]
  | n + 1 => by
    show u 0 0 * u b (n + 1) + conv (fun i => u 0 (i + 1)) (u b) n = C (b + 1 + (n + 1)) (n + 1)
    rw [conv_ext (u b) n (fun i => u 0 (i + 1)) (u 0) (fun i => by rw [u0, u0]), hockey0 b n, u_zero, Nat.one_mul]
    show C (b + (n + 1)) (n + 1) + C (b + 1 + n) n = C (b + 1 + (n + 1)) (n + 1)
    rw [show b + 1 + (n + 1) = (b + 1 + n) + 1 by lib_nat, pascal, show b + (n + 1) = b + 1 + n by lib_nat, Nat.add_comm (C (b + 1 + n) n)]

theorem upper_vand_succ (b a : Nat) (ih : ∀ n, conv (u a) (u b) n = C (a + b + 1 + n) n) :
    ∀ n, conv (u (a + 1)) (u b) n = C (a + 1 + b + 1 + n) n
  | 0 => by show u (a + 1) 0 * u b 0 = C (a + 1 + b + 1 + 0) 0; rw [u_zero, u_zero, C_zero_right]
  | n + 1 => by
    rw [conv_ext (u b) (n + 1) (u (a + 1)) (fun i => u a i + shift (u (a + 1)) i) (u_succ a), conv_add,
      conv_shift, ih (n + 1), upper_vand_succ b a ih n]
    rw [show a + 1 + b + 1 + (n + 1) = (a + b + 1 + n + 1) + 1 by lib_nat, pascal,
      show a + b + 1 + (n + 1) = a + b + 1 + n + 1 by lib_nat, show a + 1 + b + 1 + n = a + b + 1 + n + 1 by lib_nat,
      Nat.add_comm (C (a + b + 1 + n + 1) n)]

theorem upper_vand (b : Nat) : ∀ a n, conv (u a) (u b) n = C (a + b + 1 + n) n
  | 0 => fun n => by rw [hockey0 b n, Nat.zero_add]
  | a + 1 => upper_vand_succ b a (upper_vand b a)

theorem conv_ext_right (f : Nat → Nat) : ∀ k (g g' : Nat → Nat), (∀ i, g i = g' i) → conv f g k = conv f g' k
  | 0, g, g', h => by show f 0 * g 0 = f 0 * g' 0; rw [h 0]
  | k + 1, g, g', h => by
    show f 0 * g (k + 1) + conv (fun i => f (i + 1)) g k = f 0 * g' (k + 1) + conv (fun i => f (i + 1)) g' k
    rw [h (k + 1), conv_ext_right (fun i => f (i + 1)) k g g' h]

theorem u1 : ∀ i, u 1 i = i + 1
  | 0 => rfl
  | i + 1 => by
    show C (1 + (i + 1)) (i + 1) = i + 1 + 1
    rw [show 1 + (i + 1) = (1 + i) + 1 by lib_nat, pascal]
    have h := u1 i
    unfold u at h
    rw [h, show 1 + i = i + 1 by lib_nat, C_self]

/-- Weights of the r = 2 self-convolution: Σ_(i ≤ n) (i+1)(n+1−i) = C(n+3, n). -/
theorem lin_conv (n : Nat) : conv (fun i => i + 1) (fun j => j + 1) n = C (n + 3) n := by
  rw [conv_ext (fun j => j + 1) n (fun i => i + 1) (u 1) (fun i => (u1 i).symm)]
  rw [conv_ext_right (u 1) n (fun j => j + 1) (u 1) (fun i => (u1 i).symm), upper_vand 1 1 n, show 1 + 1 + 1 + n = n + 3 by lib_nat]

end LibUpperVand

#print axioms LibUpperVand.C_self
#print axioms LibUpperVand.u_succ
#print axioms LibUpperVand.hockey0
#print axioms LibUpperVand.upper_vand
#print axioms LibUpperVand.u1
#print axioms LibUpperVand.lin_conv
#print axioms LibUpperVand.conv_ext_right
#print axioms LibUpperVand.upper_vand_succ

#print axioms LibUpperVand.u_zero
#print axioms LibUpperVand.u0

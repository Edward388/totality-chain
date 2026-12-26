/-
  T330 piece 2749. found/Pnp2749 -- W53s attack (a') symmetric depth 2, step S3: the count over all k-subsets.
  For an input x and a gate function F of the number of true inputs read, SK x F n k c is the sum over all
  k-subsets K of {0, ..., n-1} of F (c + |x on K|) (subsets built by deciding the last index: out, or in). With w the
  number of true and z the number of false among the first n inputs, it is the binomial convolution
  sum_{i <= k} C(w, i) F(c + i) C(z, k - i) (sk_conv). Pascal on either side of a convolution (conv_pascal, and the
  shift form for the left factor) is proved here from LibVandermonde.
    * bv, SK, wt, zr, conv_pascal, cn, sk_conv.
  CIC dependence: none.
-/
import lib.Vandermonde
namespace Found.Pnp2749
set_option autoImplicit false
open LibBinom (C)
open LibVandermonde (conv shift)

def bv : Bool -> Nat
  | true => 1
  | false => 0

/-- Sum over all k-subsets of {0, ..., n-1} of F (c + number of true inputs in the subset). -/
def SK (x : Nat -> Bool) (F : Nat -> Nat) : Nat -> Nat -> Nat -> Nat
  | 0, 0, c => F c
  | 0, _ + 1, _ => 0
  | _ + 1, 0, c => F c
  | n + 1, k + 1, c => SK x F n (k + 1) c + SK x F n k (c + bv (x n))

def wt (x : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => wt x n + bv (x n)

def zr (x : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | n + 1 => zr x n + bv (!(x n))

/-- Pascal on the right factor of a convolution. -/
theorem conv_pascal (z : Nat) : forall (k : Nat) (f : Nat -> Nat), conv f (C (z + 1)) (k + 1) = conv f (C z) (k + 1) + conv f (C z) k
  | 0, f => by
    show f 0 * C (z + 1) 1 + f 1 * C (z + 1) 0 = (f 0 * C z 1 + f 1 * C z 0) + f 0 * C z 0
    rw [LibBinom.C_zero_right, LibBinom.C_zero_right, LibBinom.pascal z 0, LibBinom.C_zero_right]
    generalize f 0 = A
    generalize f 1 = B
    generalize C z 1 = D
    lib_nat
  | k + 1, f => by
    show f 0 * C (z + 1) (k + 2) + conv (fun i => f (i + 1)) (C (z + 1)) (k + 1) =
      (f 0 * C z (k + 2) + conv (fun i => f (i + 1)) (C z) (k + 1)) + (f 0 * C z (k + 1) + conv (fun i => f (i + 1)) (C z) k)
    rw [conv_pascal z k (fun i => f (i + 1)), LibBinom.pascal z (k + 1)]
    generalize f 0 = A
    generalize C z (k + 1) = D
    generalize C z (k + 1 + 1) = E
    generalize conv (fun i => f (i + 1)) (C z) (k + 1) = P
    generalize conv (fun i => f (i + 1)) (C z) k = Q
    lib_nat

theorem cn (c i : Nat) : c + 1 + i = c + (i + 1) := by lib_nat

/-- **The k-subset count is a binomial convolution.** -/
theorem sk_conv (x : Nat -> Bool) (F : Nat -> Nat) : forall (n k c : Nat),
    SK x F n k c = conv (fun i => C (wt x n) i * F (c + i)) (C (zr x n)) k
  | 0, 0, c => by
    show F c = C 0 0 * F (c + 0) * C 0 0
    show F c = 1 * F c * 1
    rw [Nat.one_mul, Nat.mul_one]
  | 0, k + 1, c => by
    show 0 = C 0 0 * F (c + 0) * C 0 (k + 1) + conv (fun i => C 0 (i + 1) * F (c + (i + 1))) (C 0) k
    rw [LibVandermonde.conv_zero_left (C 0) k _ (fun i => by show 0 * F (c + (i + 1)) = 0; exact Nat.zero_mul _)]
    rfl
  | n + 1, 0, c => by
    show F c = C (wt x (n + 1)) 0 * F (c + 0) * C (zr x (n + 1)) 0
    rw [LibBinom.C_zero_right, LibBinom.C_zero_right, Nat.one_mul, Nat.mul_one]
    rfl
  | n + 1, k + 1, c => by
    show SK x F n (k + 1) c + SK x F n k (c + bv (x n)) = _
    rw [sk_conv x F n (k + 1) c, sk_conv x F n k (c + bv (x n))]
    cases hx : x n with
    | false =>
      have hw : wt x (n + 1) = wt x n := by show wt x n + bv (x n) = _; rw [hx]; rfl
      have hz : zr x (n + 1) = zr x n + 1 := by show zr x n + bv (!(x n)) = _; rw [hx]; rfl
      rw [hw, hz, conv_pascal]
      rfl
    | true =>
      have hw : wt x (n + 1) = wt x n + 1 := by show wt x n + bv (x n) = _; rw [hx]; rfl
      have hz : zr x (n + 1) = zr x n := by show zr x n + bv (!(x n)) = _; rw [hx]; rfl
      rw [hw, hz]
      have hpt : forall i, C (wt x n + 1) i * F (c + i) =
          C (wt x n) i * F (c + i) + shift (fun i => C (wt x n) i * F (c + 1 + i)) i := by
        intro i
        cases i with
        | zero => show C (wt x n + 1) 0 * F (c + 0) = C (wt x n) 0 * F (c + 0) + 0; rw [LibBinom.C_zero_right, LibBinom.C_zero_right]; rfl
        | succ i =>
          show C (wt x n + 1) (i + 1) * F (c + (i + 1)) = C (wt x n) (i + 1) * F (c + (i + 1)) + C (wt x n) i * F (c + 1 + i)
          rw [LibBinom.pascal, cn]
          generalize C (wt x n) i = A
          generalize C (wt x n) (i + 1) = B
          generalize F (c + (i + 1)) = D
          lib_nat
      rw [LibVandermonde.conv_ext (C (zr x n)) (k + 1) _ _ hpt, LibVandermonde.conv_add, LibVandermonde.conv_shift]
      rfl

end Found.Pnp2749

#print axioms Found.Pnp2749.conv_pascal
#print axioms Found.Pnp2749.cn
#print axioms Found.Pnp2749.sk_conv

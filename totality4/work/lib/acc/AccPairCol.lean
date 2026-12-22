/-
  lib/acc/AccPairCol.lean — T46 shared library, P vs NP cell 5' (round 494, column form of fkM). With cp x s k the
  parity of column s over the first k blocks and cq x s k the second bit of its count (cq (k+1) = cq k xor (x_{k,s}
  and cp k), i.e. parity of C(count, 2)), the blockwise inner-product XOR is the XOR over the m columns of cq
  (fk_col): fkM m x k = XOR_{s<m} bit1(count of column s). So fkM is m independent copies of the symmetric function
  bit1 of k bits, the exact form behind W63 and window 5's W63g.
    xs, cp, cq, xor4, xs_xor, ip_xs, and_xor, ip_lin, row_col, and_comm', fk_col
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairModM
namespace LibAccPairCol
set_option autoImplicit false
open LibAccPairTouch (ipB)
open LibAccPairModM (bvM rowM fkM)

/-- XOR of f s over s < N. -/
def xs (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | N + 1 => xor (xs f N) (f N)

/-- parity of column s over the first k blocks. -/
def cp (m : Nat) (x : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (cp m x s k) (x (m * k + s))

/-- second bit of the count of column s over the first k blocks. -/
def cq (m : Nat) (x : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => xor (cq m x s k) (x (m * k + s) && cp m x s k)

theorem xor4 (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xs_xor (f g : Nat → Bool) : ∀ N, xs (fun s => xor (f s) (g s)) N = xor (xs f N) (xs g N)
  | 0 => rfl
  | N + 1 => by
    show xor (xs (fun s => xor (f s) (g s)) N) (xor (f N) (g N)) = xor (xor (xs f N) (f N)) (xor (xs g N) (g N))
    rw [xs_xor f g N, xor4]

theorem ip_xs (y z : Nat → Bool) : ∀ N, ipB y z N = xs (fun s => y s && z s) N
  | 0 => rfl
  | N + 1 => by
    show xor (ipB y z N) (y N && z N) = xor (xs (fun s => y s && z s) N) (y N && z N)
    rw [ip_xs y z N]

theorem and_xor (a b c : Bool) : (xor a b && c) = xor (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem ip_lin (y y' z : Nat → Bool) : ∀ N, ipB (fun s => xor (y s) (y' s)) z N = xor (ipB y z N) (ipB y' z N)
  | 0 => rfl
  | N + 1 => by
    show xor (ipB (fun s => xor (y s) (y' s)) z N) (xor (y N) (y' N) && z N)
      = xor (xor (ipB y z N) (y N && z N)) (xor (ipB y' z N) (y' N && z N))
    rw [ip_lin y y' z N, and_xor, xor4]

/-- a row of fkM is the inner product of the column parities with block c. -/
theorem row_col (m : Nat) (x : Nat → Bool) (c : Nat) : ∀ b, rowM m x c b = ipB (fun s => cp m x s b) (bvM m x c) m
  | 0 => by
    show false = ipB (fun _ => false) (bvM m x c) m
    exact (LibAccPairTouch.ip_zero (bvM m x c) m).symm
  | b + 1 => by
    show xor (rowM m x c b) (ipB (bvM m x b) (bvM m x c) m)
      = ipB (fun s => xor (cp m x s b) (x (m * b + s))) (bvM m x c) m
    rw [row_col m x c b, ip_lin]
    rfl

theorem and_comm' (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl

/-- **fkM is the XOR over columns of the second bit of the column count.** -/
theorem fk_col (m : Nat) (x : Nat → Bool) : ∀ k, fkM m x k = xs (fun s => cq m x s k) m
  | 0 => by
    show false = xs (fun _ => false) m
    have z : ∀ N, xs (fun _ => false) N = false := fun N => by
      induction N with
      | zero => rfl
      | succ N ih => show xor (xs (fun _ => false) N) false = false; rw [ih]; rfl
    exact (z m).symm
  | k + 1 => by
    show xor (fkM m x k) (rowM m x k k) = xs (fun s => xor (cq m x s k) (x (m * k + s) && cp m x s k)) m
    rw [fk_col m x k, row_col, ip_xs, xs_xor]
    have e : ∀ N, xs (fun s => cp m x s k && bvM m x k s) N = xs (fun s => x (m * k + s) && cp m x s k) N := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        show xor (xs (fun s => cp m x s k && bvM m x k s) N) (cp m x N k && x (m * k + N))
          = xor (xs (fun s => x (m * k + s) && cp m x s k) N) (x (m * k + N) && cp m x N k)
        rw [ih, and_comm' (cp m x N k)]
    rw [e]

end LibAccPairCol

#print axioms LibAccPairCol.xor4
#print axioms LibAccPairCol.xs_xor
#print axioms LibAccPairCol.ip_xs
#print axioms LibAccPairCol.and_xor
#print axioms LibAccPairCol.ip_lin
#print axioms LibAccPairCol.row_col
#print axioms LibAccPairCol.and_comm'
#print axioms LibAccPairCol.fk_col

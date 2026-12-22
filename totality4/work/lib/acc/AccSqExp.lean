import lib.acc.AccCrt6
import lib.acc.AccDep2Sep
import lib.acc.AccMod2Affine
/-
  lib/acc/AccSqExp.lean — T46 shared library, P vs NP cell 5' (round 426, wall W60: indicators as degree-2
  polynomials). For 0/1 inputs, the square of a linear form expands into its diagonal and twice the pair terms:
  (sum_j a_j x_j)^2 = sum_j a_j^2 x_j + 2 sum_k x_k a_k (sum_{j<k} a_j x_j) (sq_sw; pr is the pair part, each term
  an AND of two inputs). With the constant m: (S + m)^2 = sum a_j^2 x_j + 2 pr + 2 m S + m^2 (sq_shift). With
  AccCrt6.ind3 the indicator [sum_j a_j x_j ≡ v mod 3] is the residue mod 3 of the explicit degree-2 polynomial
  1 + 2 (sum a_j^2 x_j + 2 pr + 2(2v) S + (2v)^2) (ind3_sw).
    sq_sw, sq_shift, ind3_sw
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSqExp
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccDep2Sep (gsum)

/-- the pair part: sum over k of x_k a_k (sum_{j<k} a_j x_j). -/
def pr (a : Nat → Nat) (x : Nat → Bool) (n : Nat) : Nat := gsum (fun k => cond (x k) (a k * sw a x k) 0) n

theorem sq_sw (a : Nat → Nat) (x : Nat → Bool) : ∀ n,
    sw a x n * sw a x n = sw (fun j => a j * a j) x n + 2 * pr a x n
  | 0 => rfl
  | n + 1 => by
    show (sw a x n + cond (x n) (a n) 0) * (sw a x n + cond (x n) (a n) 0)
      = sw (fun j => a j * a j) x n + cond (x n) (a n * a n) 0 + 2 * (pr a x n + cond (x n) (a n * sw a x n) 0)
    have ih := sq_sw a x n
    cases x n with
    | false =>
      show (sw a x n + 0) * (sw a x n + 0) = sw (fun j => a j * a j) x n + 0 + 2 * (pr a x n + 0)
      exact ih
    | true =>
      show (sw a x n + a n) * (sw a x n + a n) = sw (fun j => a j * a j) x n + a n * a n + 2 * (pr a x n + a n * sw a x n)
      generalize hS : sw a x n = S at ih
      generalize sw (fun j => a j * a j) x n = Q at ih
      generalize pr a x n = P at ih
      generalize a n = c
      have : (S + c) * (S + c) = S * S + c * c + 2 * (c * S) := by lib_nat
      rw [this, ih]
      lib_nat

theorem sq_shift (a : Nat → Nat) (x : Nat → Bool) (n m : Nat) :
    (sw a x n + m) * (sw a x n + m) = sw (fun j => a j * a j) x n + 2 * pr a x n + 2 * m * sw a x n + m * m := by
  have h := sq_sw a x n
  generalize sw a x n = S at h ⊢
  generalize sw (fun j => a j * a j) x n = Q at h ⊢
  generalize pr a x n = P at h ⊢
  have : (S + m) * (S + m) = S * S + 2 * m * S + m * m := by lib_nat
  rw [this, h]

/-- **The indicator mod 3 of a linear form is a degree-2 polynomial mod 3.** -/
theorem ind3_sw (a : Nat → Nat) (x : Nat → Bool) (n v : Nat) :
    cond (Nat.beq (md 3 (sw a x n)) (md 3 v)) 1 0
      = md 3 (1 + 2 * (sw (fun j => a j * a j) x n + 2 * pr a x n + 2 * (2 * v) * sw a x n + 2 * v * (2 * v))) := by
  rw [LibAccCrt6.ind3, sq_shift]

end LibAccSqExp

#print axioms LibAccSqExp.sq_sw
#print axioms LibAccSqExp.sq_shift
#print axioms LibAccSqExp.ind3_sw

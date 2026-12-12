/-
  lib/QPoch.lean — T46 shared library (G920a–b): Gaussian binomials and q-Pochhammer, (X;X)_m·[m+r; m]_X = 1 in the truncated ring.

    qbin_shift     (1 − x^{j+1})·[j+d+1; j+1] = (1 − x^{j+d+1})·[j+d; j]     (from the two Pascal rules)
    qp x m         (x;x)_m = Π_{i<m}(1 − x^{i+1})
    X_pow_high     in R[X]/(X^{r+1}), Xⁿ = 0 for n > r
    qp_gb_one      in R[X]/(X^{r+1}), (X;X)_m·[m+r; m]_X = 1      (i.e. [m+r; m]_x = 1/(x;x)_m  mod x^{r+1})
  Key to the Jacobi triple product truncation (N → ∞): [2N; N+k]_{q²} ≡ 1/(q²;q²)_∞ (low degrees). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QBinomSym
import lib.JTPFinite
import lib.TPChar

namespace LibQPoch
open DetChain LibRing LibSum LibSemi LibQBinom LibQBinomSym LibJTPFinite LibTPoly LibTPChar

variable {R : Type} (K : CRing R)

/-- **(1 − x^{j+1})[n+1; j+1] = (1 − x^{n+1})[n; j]** (n = j + d). -/
theorem qbin_shift (x : R) (j d : Nat) :
    K.mul (sub K K.one (pw K x (j + 1))) (gb K x (j + d + 1) (j + 1))
      = K.mul (sub K K.one (pw K x (j + d + 1))) (gb K x (j + d) j) := by
  have p2 := pascal2 K x (j + d) j d rfl
  have p1 : gb K x (j + d + 1) (j + 1) = K.add (K.mul (pw K x (j + 1)) (gb K x (j + d) (j + 1))) (gb K x (j + d) j) := rfl
  have hx : pw K x (j + d + 1) = K.mul (pw K x (j + 1)) (pw K x d) := by
    rw [show j + d + 1 = (j + 1) + d by lib_nat, pw_add']
  rw [hx]
  have hyS : K.mul (pw K x (j + 1)) (gb K x (j + d + 1) (j + 1))
      = K.add (K.mul (pw K x (j + 1)) (gb K x (j + d) (j + 1))) (K.mul (K.mul (pw K x (j + 1)) (pw K x d)) (gb K x (j + d) j)) := by
    rw [p2]; lib_ring
  calc K.mul (sub K K.one (pw K x (j + 1))) (gb K x (j + d + 1) (j + 1))
      = K.add (gb K x (j + d + 1) (j + 1)) (K.neg (K.mul (pw K x (j + 1)) (gb K x (j + d + 1) (j + 1)))) := by
        unfold sub; lib_ring
    _ = K.add (K.add (K.mul (pw K x (j + 1)) (gb K x (j + d) (j + 1))) (gb K x (j + d) j))
          (K.neg (K.add (K.mul (pw K x (j + 1)) (gb K x (j + d) (j + 1))) (K.mul (K.mul (pw K x (j + 1)) (pw K x d)) (gb K x (j + d) j)))) := by
        rw [hyS, p1]
    _ = _ := by unfold sub; lib_ring

/-- (x;x)_m. -/
def qp (x : R) (m : Nat) : R := prodF K (fun i => sub K K.one (pw K x (i + 1))) m

variable (r : Nat)

theorem X_pow_high (n : Nat) (h : r < n) : pw (tpR K r) (X K r) n = (tpR K r).zero := by
  apply tp_ext K r
  intro k hk
  rw [coeff_X_pow K r n k hk, coeff_zero K r k hk]
  show LibLegSum.indK (toSemi K) (decide (k = n)) = K.zero
  rw [decide_eq_false (fun (e : k = n) => Nat.lt_irrefl r (Nat.lt_of_lt_of_le h (e ▸ hk)))]; rfl

/-- **General nilpotent version.** If xⁿ = 0 (n > r) then (x;x)_m·[m+r; m]_x = 1. -/
theorem qp_gb_one_nil (x : R) (hnil : ∀ n, r < n → pw K x n = K.zero) : ∀ m, K.mul (qp K x m) (gb K x (m + r) m) = K.one
  | 0 => by
    show K.mul K.one (gb K x (0 + r) 0) = K.one
    rw [gb_zero_col]; lib_ring
  | m + 1 => by
    have hs := qbin_shift K x m r
    rw [show m + 1 + r = m + r + 1 by lib_nat]
    show K.mul (K.mul (qp K x m) (sub K K.one (pw K x (m + 1)))) (gb K x (m + r + 1) (m + 1)) = K.one
    rw [K.mul_assoc, hs, hnil (m + r + 1) (Nat.lt_succ_of_le (Nat.le_add_left r m))]
    have h1 : sub K K.one K.zero = K.one := by unfold sub; lib_ring
    rw [h1, K.one_mul]
    exact qp_gb_one_nil x hnil m

/-- **(X;X)_m·[m+r; m]_X = 1 in the truncated ring.** -/
theorem qp_gb_one : ∀ m, (tpR K r).mul (qp (tpR K r) (X K r) m) (gb (tpR K r) (X K r) (m + r) m) = (tpR K r).one
  | 0 => by
    show (tpR K r).mul (tpR K r).one (gb (tpR K r) (X K r) (0 + r) 0) = (tpR K r).one
    rw [gb_zero_col]; exact (tpR K r).one_mul _
  | m + 1 => by
    let T := tpR K r
    have hs := qbin_shift T (X K r) m r
    -- (X;X)_{m+1}[m+1+r; m+1] = (X;X)_m (1 − X^{m+1})[m+r+1; m+1] = (X;X)_m (1 − X^{m+r+1})[m+r; m]
    have e1 : m + 1 + r = m + r + 1 := by lib_nat
    rw [e1]
    show T.mul (T.mul (qp T (X K r) m) (sub T T.one (pw T (X K r) (m + 1)))) (gb T (X K r) (m + r + 1) (m + 1)) = T.one
    rw [T.mul_assoc, hs, X_pow_high K r (m + r + 1) (Nat.lt_succ_of_le (Nat.le_add_left r m))]
    have h1 : sub T T.one T.zero = T.one := by unfold sub; lib_ring
    rw [h1, T.one_mul]
    exact qp_gb_one m

end LibQPoch

#print axioms LibQPoch.qbin_shift
#print axioms LibQPoch.X_pow_high
#print axioms LibQPoch.qp_gb_one
#print axioms LibQPoch.qp_gb_one_nil

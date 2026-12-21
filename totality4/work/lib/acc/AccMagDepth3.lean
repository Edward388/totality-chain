/-
  lib/acc/AccMagDepth3.lean — T46 shared library, P vs NP cells 4 and 5' (work/PNP_MAG.md, attack p2 on conv_poly):
  where the conversion exponent c = 2 appears already at depth 3. An OR of S = 2^L AND terms inside a MOD gate is
  replaced by the Razborov–Smolensky polynomial 1 − Π_{j ≤ ℓ} (1 − (Σ r_i y_i)^(p−1)); a union bound over the s gates
  needs ℓ ≥ log s = L, and expanding gives S^((p−1)·ℓ) AND terms:
    pw_mul         a^(m·k) = (a^m)^k (by hand)
    or_terms       (2^L)^((p−1)·L) = 2^(L·((p−1)·L)): the SYM∘AND size exponent is quadratic in L = log s
    depth3_break   in the linear regime L = p'·n / q the exponent L·((p−1)·L) exceeds n once q^2 < n
                   (lin_break with D' = 1): no savings for GAP-UNSAT from this conversion
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLinBreak
import lib.Semi

namespace LibAccMagDepth3

theorem assoc3 (u v a : Nat) : u * v * a = u * (v * a) := by lib_nat

theorem pw_add (a x : Nat) : ∀ y, a ^ (x + y) = a ^ x * a ^ y
  | 0 => (Nat.mul_one _).symm
  | y + 1 => (congrArg (· * a) (pw_add a x y)).trans (assoc3 _ _ a)

theorem pw_mul (a m : Nat) : ∀ k, a ^ (m * k) = (a ^ m) ^ k
  | 0 => rfl
  | k + 1 => (pw_add a (m * k) m).trans (congrArg (· * a ^ m) (pw_mul a m k))

/-- **The expanded OR layer.** -/
theorem or_terms (L p1 : Nat) : (2 ^ L) ^ (p1 * L) = 2 ^ (L * (p1 * L)) := (pw_mul 2 L (p1 * L)).symm

/-- **Depth 3 already breaks the linear regime.** -/
theorem depth3_break (p q n : Nat) (hp : 1 ≤ p) (hn : q ^ 2 < n) : q ^ 2 * n < (p * n) ^ 2 :=
  LibAccMagLinBreak.lin_break p q n 1 hp (Nat.le_refl 1) hn

end LibAccMagDepth3

#print axioms LibAccMagDepth3.assoc3
#print axioms LibAccMagDepth3.pw_add
#print axioms LibAccMagDepth3.pw_mul
#print axioms LibAccMagDepth3.or_terms
#print axioms LibAccMagDepth3.depth3_break

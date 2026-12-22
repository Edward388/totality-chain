/-
  lib/acc/AccW17.lean — T46 shared library, P vs NP cell 5' (round 29b of work/PNP_MAG.md): the arithmetic of wall W17.
  Restriction + Hastad–Goldmann (Razborov–Wigderson 1993): a random restriction that keeps each literal alive with
  probability 1/q shrinks the bottom fan-in below s only if the circuit has fewer than about q^s bottom AND gates, and
  the Hastad–Goldmann bound for GIP needs 4^s ≤ n. So the size bound obtained is q^s with 4^s ≤ n, i.e. at most
  n^t when q ≤ 4^t: a fixed power of n per unit of log q, never beyond n^{O(log q)}.
    pw_le_base   a ≤ b → a^s ≤ b^s
    pw_swap      (a^t)^s = (a^s)^t
    w17          q ≤ 4^t → 4^s ≤ n → q^s ≤ n^t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConstLocNo

namespace LibAccW17

def pw (a : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => pw a s * a

theorem pw_le_base (a b : Nat) (h : a ≤ b) : ∀ s, pw a s ≤ pw b s
  | 0 => Nat.le_refl 1
  | s + 1 => Nat.mul_le_mul (pw_le_base a b h s) h

theorem pw_mul_base (a b : Nat) : ∀ s, pw (a * b) s = pw a s * pw b s
  | 0 => rfl
  | s + 1 => by
    show pw (a * b) s * (a * b) = pw a s * a * (pw b s * b)
    rw [pw_mul_base a b s]
    generalize pw a s = x; generalize pw b s = y
    lib_nat

theorem pw_swap (a t : Nat) : ∀ s, pw (pw a t) s = pw (pw a s) t
  | 0 => by
    show 1 = pw 1 t
    induction t with
    | zero => rfl
    | succ t ih => show 1 = pw 1 t * 1; rw [Nat.mul_one]; exact ih
  | s + 1 => by
    show pw (pw a t) s * pw a t = pw (pw a s * a) t
    rw [pw_swap a t s, pw_mul_base]

/-- **W17 arithmetic.** -/
theorem w17 (q t s n : Nat) (hq : q ≤ pw 4 t) (hs : pw 4 s ≤ n) : pw q s ≤ pw n t :=
  Nat.le_trans (pw_le_base _ _ hq s) (by rw [pw_swap]; exact pw_le_base _ _ hs t)

end LibAccW17

#print axioms LibAccW17.pw_le_base
#print axioms LibAccW17.pw_mul_base
#print axioms LibAccW17.pw_swap
#print axioms LibAccW17.w17

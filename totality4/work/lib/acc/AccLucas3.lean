/-
  lib/acc/AccLucas3.lean — T46 shared library, P vs NP cell 5' (round 239, route (ii) for moduli 3^j): the Lucas step
  for C(n, 3) modulo 3 with Pascal's rule (AccBinom.ch): C(n+3, 3) = C(n, 3) + 3·C(n, 2) + 3n + 1 (ch3_step), hence
  C(3q + r, 3) = 3w + q for r < 3 (ch3_quot): C(n, 3) ≡ ⌊n/3⌋ (mod 3). Since n = 3q + r is ≡ 0 (mod 9) exactly when
  r = 0 and q ≡ 0 (mod 3), this turns a MOD 9 gate into two MOD 3 tests (on the children and on the
  AND-triples of the children).
    ch_zero_r, ch_one, ch_two_step, ch3_step, ch3_small, ch3_quot
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBinom

namespace LibAccLucas3
open LibAccBinom

theorem ch_zero_r : ∀ n, ch n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem ch_one : ∀ n, ch n 1 = n
  | 0 => rfl
  | n + 1 => by
    show ch n 0 + ch n 1 = n + 1
    rw [ch_zero_r, ch_one n, Nat.add_comm]

theorem ch_two_step (n : Nat) : ch (n + 1) 2 = ch n 2 + n := by
  show ch n 1 + ch n 2 = ch n 2 + n
  rw [ch_one, Nat.add_comm]

theorem ch3_step (n : Nat) : ch (n + 3) 3 = ch n 3 + 3 * ch n 2 + 3 * n + 1 := by
  have a1 : ch (n + 1) 3 = ch n 2 + ch n 3 := rfl
  have a2 : ch (n + 2) 3 = ch (n + 1) 2 + ch (n + 1) 3 := rfl
  have a3 : ch (n + 3) 3 = ch (n + 2) 2 + ch (n + 2) 3 := rfl
  have b1 := ch_two_step n
  have b2 := ch_two_step (n + 1)
  rw [a3, a2, a1, b2, b1]
  generalize ch n 2 = B; generalize ch n 3 = A; lib_nat

theorem ch3_small : ∀ r, r < 3 → ch r 3 = 0
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 n))

/-- **C(3q + r, 3) ≡ q (mod 3) for r < 3.** -/
theorem ch3_quot (r : Nat) (hr : r < 3) : ∀ q, ∃ w, ch (3 * q + r) 3 = 3 * w + q
  | 0 => ⟨0, by show ch (3 * 0 + r) 3 = 3 * 0 + 0; rw [show 3 * 0 + r = r by lib_nat, ch3_small r hr]⟩
  | q + 1 => by
    obtain ⟨w, hw⟩ := ch3_quot r hr q
    have e : 3 * (q + 1) + r = (3 * q + r) + 3 := by lib_nat
    rw [e, ch3_step, hw]
    exact ⟨w + ch (3 * q + r) 2 + (3 * q + r), by generalize ch (3 * q + r) 2 = B; lib_nat⟩


end LibAccLucas3

#print axioms LibAccLucas3.ch_zero_r
#print axioms LibAccLucas3.ch_one
#print axioms LibAccLucas3.ch_two_step
#print axioms LibAccLucas3.ch3_step
#print axioms LibAccLucas3.ch3_small
#print axioms LibAccLucas3.ch3_quot

/-
  lang/Euc5Rep — T49 (general α at ℓ = 5, step 4): **representatives after cutting at an empty fifth**. If no residue
  v < n lies in the fifth [jn/5, (j+1)n/5), the representative r = v (when 5v ≥ (j+1)n) or r = v + n (when
  5v < jn) satisfies 5r = (j+1)n + U with 0 ≤ U < 4n: all representatives lie in an interval of length < 4n/5.
    rep_right, rep_left
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi

namespace Euc5Rep

theorem rep_right (n j v : Nat) (hv : v < n) (h : (j + 1) * n ≤ 5 * v) : ∃ U, 5 * v = (j + 1) * n + U ∧ U < 4 * n :=
  match Nat.le.dest h with
  | ⟨U, hU⟩ => ⟨U, hU.symm, by
    have h5 : 5 * v + 5 ≤ 5 * n := Nat.mul_le_mul_left 5 hv
    have h1 : (j + 1) * n + U < 5 * n := by
      rw [hU]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 4)) h5
    have h2 : n + U ≤ (j + 1) * n + U := Nat.add_le_add_right (by
      rw [show (j + 1) * n = j * n + n by lib_nat]
      exact Nat.le_add_left n (j * n)) U
    have h3 : n + U < n + 4 * n := by
      rw [show n + 4 * n = 5 * n by lib_nat]
      exact Nat.lt_of_le_of_lt h2 h1
    exact Nat.lt_of_add_lt_add_left h3⟩

theorem rep_left (n j v : Nat) (hj : j + 1 ≤ 5) (h : 5 * v < j * n) : ∃ U, 5 * (v + n) = (j + 1) * n + U ∧ U < 4 * n :=
  match Nat.le.dest hj with
  | ⟨d, hd⟩ => ⟨5 * v + d * n, by
      calc 5 * (v + n) = 5 * v + 5 * n := by lib_nat
        _ = 5 * v + (j + 1 + d) * n := by rw [hd]
        _ = (j + 1) * n + (5 * v + d * n) := by lib_nat, by
      have h4 : j + d = 4 := Nat.succ.inj ((show j + 1 + d = (j + d) + 1 by lib_nat).symm.trans hd)
      have h1 : 5 * v + d * n < j * n + d * n := Nat.add_lt_add_right h (d * n)
      rw [show j * n + d * n = (j + d) * n by lib_nat, h4] at h1
      exact h1⟩

end Euc5Rep

#print axioms Euc5Rep.rep_right
#print axioms Euc5Rep.rep_left

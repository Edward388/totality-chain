/-
  lib/DivRem.lean — T46 shared library, cycle 259: uniqueness and existence of remainders (form x·m + r).

    uniq_rem     r < m, c < m, x·m + r = y·m + c ⇒ r = c ∧ x = y
    rem_exists   0 < m ⇒ ∃ a r, n = a·m + r ∧ r < m
    md_of_eq     n = a·m + r, r < m ⇒ md m n = r;   rem_of_eq: FTAChain.rem version   (cycle 269)
  (General-modulus version of agent1 lang/Inf13mod24.uniq_rem24, Inf7mod24.uniq_rem3, Inf5mod12·Inf7mod12.uniq_r12, mod12m;
   transfers the m·q + r form of LibMod.div_unique / spec.)
  Lean 4 core only, no axioms.
-/
import lib.ModN
import lib.FTABridge

namespace LibDivRem
open LibMod

theorem uniq_rem {m x y r c : Nat} (hr : r < m) (hc : c < m) (h : x * m + r = y * m + c) : r = c ∧ x = y := by
  have h' : m * x + r = m * y + c := by rw [Nat.mul_comm m x, Nat.mul_comm m y]; exact h
  have := div_unique x y r c hr hc h'
  exact ⟨this.2, this.1⟩

theorem rem_exists {m : Nat} (hm : 0 < m) (n : Nat) : ∃ a r, n = a * m + r ∧ r < m :=
  ⟨dv m n, md m n, by rw [Nat.mul_comm]; exact spec m n, md_lt hm n⟩

theorem md_of_eq {m n a r : Nat} (h : n = a * m + r) (hr : r < m) : md m n = r :=
  (md_unique hr (by rw [h, Nat.mul_comm])).1

theorem rem_of_eq {m n a r : Nat} (h : n = a * (m + 1) + r) (hr : r < m + 1) : FTAChain.rem (m + 1) n = r := by
  rw [LibFTAB.rem_eq_md]; exact md_of_eq h hr

example (x y r c : Nat) (hr : r < 24) (hc : c < 24) (h : x * 24 + r = y * 24 + c) : r = c := (uniq_rem hr hc h).1

end LibDivRem

#print axioms LibDivRem.uniq_rem
#print axioms LibDivRem.rem_exists
#print axioms LibDivRem.md_of_eq
#print axioms LibDivRem.rem_of_eq

/-
  hodge/ExistsIrr.lean — T41 cycle 295 (goal G38): for every m = 4q ≥ 32 the Fermat variety has a balanced (Hodge)
  irreducible character of length 6, explicitly AP(m/4) + (m/2 + 4, m − 8).

  Lean 4 core plus hodge/APPairGen (ap_pair_bal_gen), hodge/APPairIrrGen (fam1_indec_q), lib/Semi (lib_nat).
-/
import hodge.APPairGen
import hodge.APPairIrrGen
import hodge.APDoubleAll
import hodge.APDoubleAll5
import hodge.APDouble2

namespace ExistsIrr
open Indecomp

theorem exists_irr (q : Nat) (hq : 8 ≤ q) :
    ∃ c : List Nat, c.length = 6 ∧ bal (4 * q) c = true ∧ indec (4 * q) c = true := by
  have ⟨r, hr⟩ := Nat.le.dest hq
  have hb : 8 * 1 + (24 + 4 * r) = 4 * q := by rw [← hr]; lib_nat
  have hb' : 8 + (24 + 4 * r) = 4 * q := by rw [← hr]; lib_nat
  refine ⟨[1, 1 + q, 1 + 2 * q, 1 + 3 * q, 2 * q + 4 * 1, 24 + 4 * r], rfl, ?_, ?_⟩
  · exact APPairGen.ap_pair_bal_gen q 1 (24 + 4 * r) (Nat.succ_pos 0)
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 5)) hq) hb
  · have := APPairIrrGen.fam1_indec_q q (24 + 4 * r) hq hb'
    rw [show 2 * q + 4 * 1 = 2 * q + 4 by lib_nat]; exact this

/-- **Threefolds (length 5): every m = 30 + 6r.** -/
theorem exists_irr5 (r : Nat) :
    ∃ c : List Nat, c.length = 5 ∧ bal (30 + 6 * r) c = true ∧ indec (30 + 6 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleAll.d3_both r
  refine ⟨APDoubleIrr.co3.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 30 + 6 * r = 15 + 3 * r + (15 + 3 * r) by lib_nat]; exact h1
  · rw [show 30 + 6 * r = 28 + 6 * r + 2 by lib_nat]; exact h2

/-- **Fivefolds (length 7): every m = 10p, p ≥ 9.** -/
theorem exists_irr7_even (r : Nat) :
    ∃ c : List Nat, c.length = 7 ∧ bal (100 + 20 * r) c = true ∧ indec (100 + 20 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleAll5.d5e_both r
  refine ⟨APDoubleIrr5.coE.map (APDoubleIrr5.evE r), rfl, ?_, ?_⟩
  · rw [show 100 + 20 * r = 50 + 10 * r + (50 + 10 * r) by lib_nat]; exact h1
  · rw [show 100 + 20 * r = 98 + 20 * r + 2 by lib_nat]; exact h2

theorem exists_irr7_odd (r : Nat) :
    ∃ c : List Nat, c.length = 7 ∧ bal (90 + 20 * r) c = true ∧ indec (90 + 20 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleAll5.d5o_both r
  refine ⟨APDoubleIrr5.coO.map (APDoubleIrr5.evE r), rfl, ?_, ?_⟩
  · rw [show 90 + 20 * r = 45 + 10 * r + (45 + 10 * r) by lib_nat]; exact h1
  · rw [show 90 + 20 * r = 88 + 20 * r + 2 by lib_nat]; exact h2

/-- **Length 8: every m = 78 + 6r.** -/
theorem exists_irr8 (r : Nat) :
    ∃ c : List Nat, c.length = 8 ∧ bal (78 + 6 * r) c = true ∧ indec (78 + 6 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleAll.d6_both r
  refine ⟨APDoubleIrr.co6.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 78 + 6 * r = 39 + 3 * r + (39 + 3 * r) by lib_nat]; exact h1
  · rw [show 78 + 6 * r = 76 + 6 * r + 2 by lib_nat]; exact h2

/-- **Length 10: every m = 128 + 8r.** -/
theorem exists_irr10 (r : Nat) :
    ∃ c : List Nat, c.length = 10 ∧ bal (128 + 8 * r) c = true ∧ indec (128 + 8 * r) c = true := by
  have ⟨h1, h2⟩ := APDoubleAll.d8_both r
  refine ⟨APDoubleIrr.co8.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 128 + 8 * r = 64 + 4 * r + (64 + 4 * r) by lib_nat]; exact h1
  · rw [show 128 + 8 * r = 126 + 8 * r + 2 by lib_nat]; exact h2

/-- **Length 4 (surfaces): every m = 10 + 2r.** -/
theorem exists_irr4 (r : Nat) :
    ∃ c : List Nat, c.length = 4 ∧ bal (10 + 2 * r) c = true ∧ indec (10 + 2 * r) c = true := by
  have ⟨h1, h2⟩ := APDouble2.d2_both r
  refine ⟨APDouble2.co2.map (APPairIrrGen.ev r), rfl, ?_, ?_⟩
  · rw [show 10 + 2 * r = 5 + r + (5 + r) by lib_nat]; exact h1
  · rw [show 10 + 2 * r = 8 + 2 * r + 2 by lib_nat]; exact h2

end ExistsIrr

#print axioms ExistsIrr.exists_irr
#print axioms ExistsIrr.exists_irr5
#print axioms ExistsIrr.exists_irr7_even
#print axioms ExistsIrr.exists_irr7_odd
#print axioms ExistsIrr.exists_irr8
#print axioms ExistsIrr.exists_irr10
#print axioms ExistsIrr.exists_irr4

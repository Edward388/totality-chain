/-
  lib/acc/AccTabShape.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: exact shape of the field
  tables (requested by window 5, 2026-12-19 23:33 PST). tabL g N has N rows (LibAccLEncF.len_tabL), its i-th row
  (i < N) is rowFrom (g i) 0 N (row_tabL) and every row has exactly N entries (rowlen_tabL); the j-th entry of row i
  is g i j (LibAccFieldTable.tab_get).
    row_tabL, rowlen_tabL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAdvClamp

namespace LibAccTabShape
open LibAccFieldTable LibAccLEncF

theorem row_tabL (g : Nat → Nat → Nat) (N i : Nat) (hi : i < N) : getL [] (tabL g N) i = rowFrom (g i) 0 N := by
  unfold tabL
  rw [get_rowFrom [] _ N 0 i hi, Nat.zero_add]

theorem rowlen_tabL (g : Nat → Nat → Nat) (N : Nat) : ∀ r, r ∈ tabL g N → r.length = N := by
  intro r hr
  unfold tabL at hr
  exact mem_rowFrom (fun r : List Nat => r.length = N) (fun i => rowFrom (g i) 0 N) (fun i => len_rowFrom (g i) 0 N)
    N 0 r hr

end LibAccTabShape

#print axioms LibAccTabShape.row_tabL
#print axioms LibAccTabShape.rowlen_tabL

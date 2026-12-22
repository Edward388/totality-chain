/-
  lib/acc/AccFieldCost49.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F49: the rows of the SYM
  table symL P K (AccSymSeed) are the monomials of P, so if every monomial of P has at most r variables the rows have
  length at most r (the row hypothesis of cellsP_bits, AccFieldCost48):
      MonLe r P → RowsLe r (symL P K)                                                            (rows_symL)
    rows_app, rows_repL, rows_repK, rows_posL, rows_negL, rows_symL
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost48

namespace LibAccFieldCost49
open LibAccPolAnd LibAccSymSeed LibAccFieldCost48

/-- every monomial has at most r variables. -/
def MonLe (r : Nat) : List (Int × List Nat) → Prop
  | [] => True
  | (_, ms) :: P => ms.length ≤ r ∧ MonLe r P

theorem rows_app (r : Nat) : ∀ (l m : List (List Nat)), RowsLe r l → RowsLe r m → RowsLe r (appL l m)
  | [], _, _, hm => hm
  | _ :: l, m, ⟨h1, h2⟩, hm => ⟨h1, rows_app r l m h2 hm⟩

theorem rows_repL (r : Nat) (ms : List Nat) (h : ms.length ≤ r) : ∀ c, RowsLe r (repL ms c)
  | 0 => trivial
  | c + 1 => ⟨h, rows_repL r ms h c⟩

theorem rows_repK (r : Nat) (l : List (List Nat)) (h : RowsLe r l) : ∀ K, RowsLe r (repK l K)
  | 0 => trivial
  | K + 1 => rows_app r l _ h (rows_repK r l h K)

theorem rows_posL (r : Nat) : ∀ P, MonLe r P → RowsLe r (posL P)
  | [], _ => trivial
  | (_, _) :: P, ⟨h1, h2⟩ => rows_app r _ _ (rows_repL r _ h1 _) (rows_posL r P h2)

theorem rows_negL (r : Nat) : ∀ P, MonLe r P → RowsLe r (negL P)
  | [], _ => trivial
  | (_, _) :: P, ⟨h1, h2⟩ => rows_app r _ _ (rows_repL r _ h1 _) (rows_negL r P h2)

/-- **The rows of the SYM table are short.** -/
theorem rows_symL (r : Nat) (P : List (Int × List Nat)) (K : Nat) (h : MonLe r P) : RowsLe r (symL P K) :=
  rows_app r _ _ (rows_posL r P h) (rows_repK r _ (rows_negL r P h) K)

end LibAccFieldCost49

#print axioms LibAccFieldCost49.rows_app
#print axioms LibAccFieldCost49.rows_repL
#print axioms LibAccFieldCost49.rows_repK
#print axioms LibAccFieldCost49.rows_posL
#print axioms LibAccFieldCost49.rows_negL
#print axioms LibAccFieldCost49.rows_symL

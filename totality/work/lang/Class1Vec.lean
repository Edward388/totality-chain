/-
  lang/Class1Vec — T51 / G4 (b1) at all n, (sw4) class 1: **the vectors of value 1 of N(X + B Y) + N(Y) are the four
  (±1, 0) and (∓B, ±1)**: (X + B Y, Y) is a unit on an axis (lang/H1Vec.h1_vec).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.H1Vec
import lang.HermChange
import lib.IntRing

namespace Class1Vec

open Euc11 (en)
open HermRed (ml)
open HermChange (add)

theorem solve (X B Y W : Int × Int) (h : add X (ml B Y) = W) : X = add W (ml B (-Y.1, -Y.2)) := by
  have h1 : X.1 + (B.1 * Y.1 - 3 * (B.2 * Y.2)) = W.1 := congrArg Prod.fst h
  have h2 : X.2 + (B.1 * Y.2 + B.2 * Y.1 + B.2 * Y.2) = W.2 := congrArg Prod.snd h
  refine Prod.ext ?_ ?_
  · show X.1 = W.1 + (B.1 * (-Y.1) - 3 * (B.2 * (-Y.2)))
    rw [← h1]
    lib_int
  · show X.2 = W.2 + (B.1 * (-Y.2) + B.2 * (-Y.1) + B.2 * (-Y.2))
    rw [← h2]
    lib_int

theorem vec (X B Y : Int × Int) (h : en (add X (ml B Y)) + en Y = 1) :
    ((X = add (1, 0) (ml B (-Y.1, -Y.2)) ∨ X = add (-1, 0) (ml B (-Y.1, -Y.2))) ∧ Y = (0, 0)) ∨
    (X = add (0, 0) (ml B (-Y.1, -Y.2)) ∧ (Y = (1, 0) ∨ Y = (-1, 0))) := by
  rcases H1Vec.h1_vec (add X (ml B Y)) Y h with ⟨hx | hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨Or.inl (solve X B Y _ hx), hy⟩
  · exact Or.inl ⟨Or.inr (solve X B Y _ hx), hy⟩
  · exact Or.inr ⟨solve X B Y _ hx, hy⟩

end Class1Vec

#print axioms Class1Vec.solve
#print axioms Class1Vec.vec

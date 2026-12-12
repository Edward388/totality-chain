/-
  lib/PairSqLower.lean — T46 shared library: a lower bound for the pair-square sum by one gap (ordered ring).

    two_row     2 (rowSq a l + rowSq b l) ≥ m (a − b)²        (m = length l)
    pairSq_lower   n (a − b)² ≤ 2 · pairSq (a :: b :: l)     (n = m + 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Esym2Var

namespace LibPairSqLower
open DetChain LibRing YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R) (O : ORing K)

theorem two_row (a b : R) : ∀ l : List R,
    O.le (K.mul (castN K l.length) (K.mul (sub K a b) (sub K a b)))
      (K.add (K.add (rowSq K a l) (rowSq K b l)) (K.add (rowSq K a l) (rowSq K b l)))
  | [] => by
    show O.le (K.mul K.zero (K.mul (sub K a b) (sub K a b))) (K.add (K.add K.zero K.zero) (K.add K.zero K.zero))
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_refl K.zero)
  | c :: l => by
    have h1 := two_row a b l
    have h2 := LibPsumCS.sq_nn_ K O (sub K (K.add a b) (K.add c c))
    show O.le (K.mul (K.add K.one (castN K l.length)) (K.mul (sub K a b) (sub K a b)))
      (K.add (K.add (K.add (K.mul (sub K a c) (sub K a c)) (rowSq K a l)) (K.add (K.mul (sub K b c) (sub K b c)) (rowSq K b l)))
        (K.add (K.add (K.mul (sub K a c) (sub K a c)) (rowSq K a l)) (K.add (K.mul (sub K b c) (sub K b c)) (rowSq K b l))))
    have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2) (O.le_refl (K.mul (sub K a b) (sub K a b)))
    exact congr_le K O (by unfold sub; lib_ring) (by unfold sub; lib_ring) h3

theorem pairSq_lower (a b : R) (l : List R) :
    O.le (K.mul (castN K (a :: b :: l).length) (K.mul (sub K a b) (sub K a b)))
      (K.add (pairSq K (a :: b :: l)) (pairSq K (a :: b :: l))) := by
  have h1 := two_row K O a b l
  have h2 := LibEsym2Var.pairSq_nn K O l
  show O.le (K.mul (K.add K.one (K.add K.one (castN K l.length))) (K.mul (sub K a b) (sub K a b)))
    (K.add (K.add (K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l)) (K.add (rowSq K b l) (pairSq K l)))
      (K.add (K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l)) (K.add (rowSq K b l) (pairSq K l))))
  have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 (O.add_le_add _ _ _ _ h2 h2))
    (O.le_refl (K.add (K.mul (sub K a b) (sub K a b)) (K.mul (sub K a b) (sub K a b))))
  exact congr_le K O (by lib_ring) (by lib_ring) h3

end LibPairSqLower

#print axioms LibPairSqLower.two_row
#print axioms LibPairSqLower.pairSq_lower

/-
  lib/PairSqSublist.lean — T46 shared library: spread and power sums are monotone under sublists (ordered ring).

    rowSq_sub    S ⊑ l ⇒ rowSq a S ≤ rowSq a l
    pairSq_sub   S ⊑ l ⇒ pairSq S ≤ pairSq l
    psum_sub     S ⊑ l, entries of l ≥ 0 ⇒ p_k(S) ≤ p_k(l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Esym2Var
import lib.ChebPow

namespace LibPairSqSublist
open DetChain LibRing LibNewton YMChain LibPascalLC LibPsumVar LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem rowSq_sub (a : R) {S l : List R} (h : List.Sublist S l) : O.le (rowSq K a S) (rowSq K a l) := by
  induction h with
  | slnil => exact O.le_refl _
  | cons b _ ih =>
    show O.le _ (K.add (K.mul (sub K a b) (sub K a b)) _)
    exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (LibPsumCS.sq_nn_ K O (sub K a b)) ih)
  | cons_cons b _ ih => exact O.add_le_add _ _ _ _ (O.le_refl _) ih

theorem pairSq_sub {S l : List R} (h : List.Sublist S l) : O.le (pairSq K S) (pairSq K l) := by
  induction h with
  | slnil => exact O.le_refl _
  | cons b _ ih =>
    show O.le _ (K.add (rowSq K b _) _)
    exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (LibEsym2Var.rowSq_nn K O b _) ih)
  | cons_cons b h' ih => exact O.add_le_add _ _ _ _ (rowSq_sub K O b h') ih

theorem psum_sub (k : Nat) {S l : List R} (h : List.Sublist S l) :
    (∀ x, List.Mem x l → O.le K.zero x) → O.le (psum K S k) (psum K l k) := by
  induction h with
  | slnil => intro _; exact O.le_refl _
  | cons b _ ih =>
    intro hl
    show O.le _ (K.add (pw K b k) _)
    exact congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (pw_nonneg K O b (hl b (List.Mem.head _)) k) (ih (fun x hm => hl x (List.Mem.tail b hm))))
  | cons_cons b _ ih =>
    intro hl
    exact O.add_le_add _ _ _ _ (O.le_refl _) (ih (fun x hm => hl x (List.Mem.tail b hm)))

end LibPairSqSublist

#print axioms LibPairSqSublist.rowSq_sub
#print axioms LibPairSqSublist.pairSq_sub
#print axioms LibPairSqSublist.psum_sub

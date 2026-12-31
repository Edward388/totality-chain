/-
  lib/PairSqApp.lean — T46 shared library: the pair-square sum of a concatenation.

    rowSq_app      rowSq a (l₁ ++ l₂) = rowSq a l₁ + rowSq a l₂
    crossSq        Σ_{a ∈ l₁, b ∈ l₂} (a − b)²
    pairSq_app     pairSq (l₁ ++ l₂) = pairSq l₁ + pairSq l₂ + crossSq l₁ l₂     (any commutative ring)
    pairSq_app_ge  pairSq l₁ + pairSq l₂ ≤ pairSq (l₁ ++ l₂)                    (ordered ring)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Esym2Var

namespace LibPairSqApp
open DetChain LibRing YMChain LibPascalLC LibPsumVar

variable {R : Type} (K : CRing R)

theorem rowSq_app (a : R) (l2 : List R) : ∀ l1 : List R, rowSq K a (l1 ++ l2) = K.add (rowSq K a l1) (rowSq K a l2)
  | [] => by show rowSq K a l2 = K.add K.zero (rowSq K a l2); lib_ring
  | b :: l1 => by
    show K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a (l1 ++ l2)) =
      K.add (K.add (K.mul (sub K a b) (sub K a b)) (rowSq K a l1)) (rowSq K a l2)
    rw [rowSq_app a l2 l1]; lib_ring

def crossSq (l2 : List R) : List R → R
  | [] => K.zero
  | a :: l1 => K.add (rowSq K a l2) (crossSq l2 l1)

theorem pairSq_app (l2 : List R) : ∀ l1 : List R,
    pairSq K (l1 ++ l2) = K.add (K.add (pairSq K l1) (pairSq K l2)) (crossSq K l2 l1)
  | [] => by show pairSq K l2 = K.add (K.add K.zero (pairSq K l2)) K.zero; lib_ring
  | a :: l1 => by
    show K.add (rowSq K a (l1 ++ l2)) (pairSq K (l1 ++ l2)) =
      K.add (K.add (K.add (rowSq K a l1) (pairSq K l1)) (pairSq K l2)) (K.add (rowSq K a l2) (crossSq K l2 l1))
    rw [rowSq_app K a l2 l1, pairSq_app l2 l1]; lib_ring

theorem crossSq_nn (O : ORing K) (l2 : List R) : ∀ l1 : List R, O.le K.zero (crossSq K l2 l1)
  | [] => O.le_refl _
  | a :: l1 => congr_le K O (by lib_ring) rfl
      (O.add_le_add _ _ _ _ (LibEsym2Var.rowSq_nn K O a l2) (crossSq_nn O l2 l1))

theorem pairSq_app_ge (O : ORing K) (l1 l2 : List R) :
    O.le (K.add (pairSq K l1) (pairSq K l2)) (pairSq K (l1 ++ l2)) := by
  rw [pairSq_app K l2 l1]
  exact congr_le K O (by lib_ring) rfl
    (O.add_le_add _ _ _ _ (O.le_refl (K.add (pairSq K l1) (pairSq K l2))) (crossSq_nn K O l2 l1))

end LibPairSqApp

#print axioms LibPairSqApp.rowSq_app
#print axioms LibPairSqApp.pairSq_app
#print axioms LibPairSqApp.pairSq_app_ge

#print axioms LibPairSqApp.crossSq_nn

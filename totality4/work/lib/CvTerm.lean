/-
  lib/CvTerm.lean — T46 shared library: one term bounds a nonnegative convolution; split bounds for e and h.

    cv_term      f, g ≥ 0:  f i · g j ≤ (f ⋆ g)(i + j)
    esym_term    x_i ≥ 0:  e_i(l₁) e_j(l₂) ≤ e_{i+j}(l₁ ++ l₂)
    hh_term      x_i ≥ 0:  h_i(l₁) h_j(l₂) ≤ h_{i+j}(l₁ ++ l₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SymSplitLB

namespace LibCvTerm
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2 LibLCGeom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cv_term : ∀ (i : Nat) (f g : Nat → R), (∀ a, O.le K.zero (f a)) → (∀ b, O.le K.zero (g b)) →
    ∀ j, O.le (K.mul (f i) (g j)) (cv K f g (i + j))
  | 0, f, g, hf, hg, 0 => by rw [Nat.zero_add]; exact O.le_refl _
  | 0, f, g, hf, hg, j + 1 => by
    rw [Nat.zero_add]
    show O.le _ (K.add (K.mul (f 0) (g (j + 1))) (cv K (fun a => f (a + 1)) g j))
    exact le_of_diff K O (cv_nonneg K O j _ g (fun a => hf (a + 1)) hg) rfl
  | i + 1, f, g, hf, hg, j => by
    rw [Nat.succ_add]
    show O.le _ (K.add (K.mul (f 0) (g (i + j + 1))) (cv K (fun a => f (a + 1)) g (i + j)))
    have ih := cv_term i (fun a => f (a + 1)) g (fun a => hf (a + 1)) hg j
    exact O.le_trans _ _ _ ih (congr_le K O (show K.add K.zero _ = _ by lib_ring) rfl
      (O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (hf 0) (hg _)) (O.le_refl _)))

theorem esym_term (l1 l2 : List R) (h1 : ∀ x, List.Mem x l1 → O.le K.zero x) (h2 : ∀ x, List.Mem x l2 → O.le K.zero x) (i j : Nat) :
    O.le (K.mul (esym K l1 i) (esym K l2 j)) (esym K (l1 ++ l2) (i + j)) := by
  rw [LibEsymApp.esym_app]; exact cv_term K O i _ _ (esym_nn K O l1 h1) (esym_nn K O l2 h2) j

theorem hh_term (l1 l2 : List R) (h1 : ∀ x, List.Mem x l1 → O.le K.zero x) (h2 : ∀ x, List.Mem x l2 → O.le K.zero x) (i j : Nat) :
    O.le (K.mul (hh K l1 i) (hh K l2 j)) (hh K (l1 ++ l2) (i + j)) := by
  rw [LibHHApp.hh_app]; exact cv_term K O i _ _ (hh_nn K O l1 h1) (hh_nn K O l2 h2) j

end LibCvTerm

#print axioms LibCvTerm.esym_term
#print axioms LibCvTerm.hh_term

#print axioms LibCvTerm.cv_term

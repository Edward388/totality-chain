/-
  lib/SymSplitLB.lean — T46 shared library: superadditivity of symmetric sums under concatenation (nonnegative entries).

    cv_ends       f, g ≥ 0:  f 0 · g (k+1) + f (k+1) · g 0 ≤ (f ⋆ g)(k+1)
    esym_split    x_i ≥ 0, k ≥ 1:  e_k(l₁) + e_k(l₂) ≤ e_k(l₁ ++ l₂)
    hh_split      x_i ≥ 0, k ≥ 1:  h_k(l₁) + h_k(l₂) ≤ h_k(l₁ ++ l₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHApp
import lib.EsymApp
import lib.SymMono

namespace LibSymSplitLB
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2 LibEsymRev LibLCGeom

variable {R : Type} (K : CRing R) (O : ORing K)

theorem cv_ends (f g : Nat → R) (hf : ∀ i, O.le K.zero (f i)) (hg : ∀ j, O.le K.zero (g j)) :
    ∀ k, O.le (K.add (K.mul (f 0) (g (k + 1))) (K.mul (f (k + 1)) (g 0))) (cv K f g (k + 1))
  | 0 => by
    show O.le _ (K.add (K.mul (f 0) (g 1)) (K.mul (f 1) (g 0)))
    exact O.le_refl _
  | k + 1 => by
    show O.le _ (K.add (K.mul (f 0) (g (k + 2))) (cv K (fun i => f (i + 1)) g (k + 1)))
    have ih : O.le (K.add (K.mul (f 1) (g (k + 1))) (K.mul (f (k + 2)) (g 0))) (cv K (fun i => f (i + 1)) g (k + 1)) :=
      cv_ends (fun i => f (i + 1)) g (fun i => hf (i + 1)) hg k
    have hrest : O.le K.zero (K.mul (f 1) (g (k + 1))) := O.mul_nonneg _ _ (hf 1) (hg _)
    -- (fun i => f (i+1)) 0 · g (k+1) + f (k+2) g 0 ≤ cv … ; drop the first summand
    have h2 : O.le (K.mul (f (k + 2)) (g 0)) (cv K (fun i => f (i + 1)) g (k + 1)) :=
      O.le_trans _ _ _ (le_of_diff K O hrest (by lib_ring)) ih
    exact O.add_le_add _ _ _ _ (O.le_refl _) h2

theorem esym_split (l1 l2 : List R) (h1 : ∀ x, List.Mem x l1 → O.le K.zero x) (h2 : ∀ x, List.Mem x l2 → O.le K.zero x) (k : Nat) :
    O.le (K.add (esym K l1 (k + 1)) (esym K l2 (k + 1))) (esym K (l1 ++ l2) (k + 1)) := by
  rw [LibEsymApp.esym_app]
  have h := cv_ends K O (esym K l1) (esym K l2) (esym_nn K O l1 h1) (esym_nn K O l2 h2) k
  rw [esym_zero, esym_zero] at h
  exact congr_le K O (by lib_ring) rfl h

theorem hh_split (l1 l2 : List R) (h1 : ∀ x, List.Mem x l1 → O.le K.zero x) (h2 : ∀ x, List.Mem x l2 → O.le K.zero x) (k : Nat) :
    O.le (K.add (hh K l1 (k + 1)) (hh K l2 (k + 1))) (hh K (l1 ++ l2) (k + 1)) := by
  rw [LibHHApp.hh_app]
  have h := cv_ends K O (hh K l1) (hh K l2) (hh_nn K O l1 h1) (hh_nn K O l2 h2) k
  rw [hh_zero, hh_zero] at h
  exact congr_le K O (by lib_ring) rfl h

end LibSymSplitLB

#print axioms LibSymSplitLB.esym_split
#print axioms LibSymSplitLB.hh_split

#print axioms LibSymSplitLB.cv_ends

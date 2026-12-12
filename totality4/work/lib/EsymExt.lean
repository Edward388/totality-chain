/-
  lib/EsymExt.lean — T46 shared library: adding nonnegative entries can only increase e_k and h_k.

    esym_cons_ge   x_i ≥ 0, c ≥ 0:  e_k(l) ≤ e_k(c :: l)
    esym_app_ge    x_i ≥ 0:  e_k(l₁) ≤ e_k(l₁ ++ l₂)
    hh_app_ge      x_i ≥ 0:  h_k(l₁) ≤ h_k(l₁ ++ l₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CvTerm

namespace LibEsymExt
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2 LibEsymRev LibCvTerm

variable {R : Type} (K : CRing R) (O : ORing K)

theorem esym_cons_ge (c : R) (hc : O.le K.zero c) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    ∀ k, O.le (esym K l k) (esym K (c :: l) k)
  | 0 => by rw [esym_zero, esym_zero]; exact O.le_refl _
  | k + 1 => le_of_diff K O (O.mul_nonneg _ _ hc (esym_nn K O l hx k)) rfl

theorem esym_app_ge (l1 l2 : List R) (h1 : ∀ x, List.Mem x l1 → O.le K.zero x) (h2 : ∀ x, List.Mem x l2 → O.le K.zero x) (k : Nat) :
    O.le (esym K l1 k) (esym K (l1 ++ l2) k) := by
  have h := esym_term K O l1 l2 h1 h2 k 0
  rw [esym_zero, Nat.add_zero] at h
  exact congr_le K O (by lib_ring) rfl h

theorem hh_app_ge (l1 l2 : List R) (h1 : ∀ x, List.Mem x l1 → O.le K.zero x) (h2 : ∀ x, List.Mem x l2 → O.le K.zero x) (k : Nat) :
    O.le (hh K l1 k) (hh K (l1 ++ l2) k) := by
  have h := hh_term K O l1 l2 h1 h2 k 0
  rw [hh_zero, Nat.add_zero] at h
  exact congr_le K O (by lib_ring) rfl h

end LibEsymExt

#print axioms LibEsymExt.esym_cons_ge
#print axioms LibEsymExt.esym_app_ge
#print axioms LibEsymExt.hh_app_ge

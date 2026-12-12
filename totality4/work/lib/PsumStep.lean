/-
  lib/PsumStep.lean — T46 shared library: one step in the exponent of a power sum, bounded by the range.

    psum_step_le   0 ≤ x_i ≤ M:      p_(k+1) ≤ M · p_k
    psum_step_ge   0 ≤ m ≤ x_i:      m · p_k ≤ p_(k+1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumBasic

namespace LibPsumStep
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_step_le (M : R) (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x M) →
    O.le (psum K l (k + 1)) (K.mul M (psum K l k))
  | [], _ => by
    show O.le K.zero (K.mul M K.zero)
    exact congr_le K O rfl (by lib_ring) (O.le_refl K.zero)
  | a :: l, h => by
    have ha := h a (List.Mem.head l)
    have h1 := O.mul_le_mul_right _ _ _ ha.2 (pw_nonneg K O a ha.1 k)
    show O.le (K.add (K.mul (pw K a k) a) (psum K l (k + 1))) (K.mul M (K.add (pw K a k) (psum K l k)))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ h1 (psum_step_le M k l (fun x hm => h x (List.Mem.tail a hm))))

theorem psum_step_ge (m : R) (hm : O.le K.zero m) (k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le m x) →
    O.le (K.mul m (psum K l k)) (psum K l (k + 1))
  | [], _ => by
    show O.le (K.mul m K.zero) K.zero
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.zero)
  | a :: l, h => by
    have ha := h a (List.Mem.head l)
    have h1 := O.mul_le_mul_right _ _ _ ha (pw_nonneg K O a (O.le_trans _ _ _ hm ha) k)
    show O.le (K.mul m (K.add (pw K a k) (psum K l k))) (K.add (K.mul (pw K a k) a) (psum K l (k + 1)))
    exact congr_le K O (by lib_ring) (by lib_ring)
      (O.add_le_add _ _ _ _ h1 (psum_step_ge m hm k l (fun x hx => h x (List.Mem.tail a hx))))

end LibPsumStep

#print axioms LibPsumStep.psum_step_le
#print axioms LibPsumStep.psum_step_ge

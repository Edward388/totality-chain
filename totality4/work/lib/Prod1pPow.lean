/-
  lib/Prod1pPow.lean — T46 shared library: Π (1 + x_i) ≤ (1 + p_1)^n for nonnegative entries (ordered ring).

    prod1p_pow   x_i ≥ 0:  Π (1 + x_i) ≤ (1 + p_1)^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Weierstrass

namespace LibProd1pPow
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibEsymSumProd

variable {R : Type} (K : CRing R) (O : ORing K)

theorem one_add_nn (a : R) (ha : O.le K.zero a) : O.le K.zero (K.add K.one a) :=
  congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) ha)

theorem prod1p_pow : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (prod1p K l) (pw K (K.add K.one (psum K l 1)) l.length)
  | [], _ => O.le_refl _
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have hp := LibPsumBasic.psum_nn K O 1 l hl
    have hP : O.le (K.add K.one (psum K l 1)) (K.add K.one (K.add (K.mul K.one a) (psum K l 1))) :=
      congr_le K O (by lib_ring) (by lib_ring)
        (O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (psum K l 1))) ha)
    have hA : O.le (K.add K.one a) (K.add K.one (K.add (K.mul K.one a) (psum K l 1))) :=
      congr_le K O (by lib_ring) (by lib_ring)
        (O.add_le_add _ _ _ _ (O.le_refl (K.add K.one a)) hp)
    have h1 := O.le_trans _ _ _ (prod1p_pow l hl)
      (pw_mono K O _ _ (one_add_nn K O _ hp) hP l.length)
    have h2 := O.mul_le_mul_right _ _ _ h1 (one_add_nn K O a ha)
    have hpw := pw_nonneg K O _ (O.le_trans _ _ _ (one_add_nn K O _ hp) hP) l.length
    have h3 := O.mul_le_mul_right _ _ _ hA hpw
    show O.le (K.mul (K.add K.one a) (prod1p K l))
      (K.mul (pw K (K.add K.one (K.add (K.mul K.one a) (psum K l 1))) l.length) (K.add K.one (K.add (K.mul K.one a) (psum K l 1))))
    exact O.le_trans _ _ _ (congr_le K O (by lib_ring) rfl h2) (congr_le K O (by lib_ring) (by lib_ring) h3)

end LibProd1pPow

#print axioms LibProd1pPow.prod1p_pow

#print axioms LibProd1pPow.one_add_nn

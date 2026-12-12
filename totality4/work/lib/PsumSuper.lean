/-
  lib/PsumSuper.lean — T46 shared library: power sums are submultiplicative in the exponent.

    psum_super   x_i ≥ 0:  p_(j+k) ≤ p_j · p_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumCheb

namespace LibPsumSuper
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibPsumBasic LibPsumCheb

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_super (j k : Nat) : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (psum K l (j + k)) (K.mul (psum K l j) (psum K l k))
  | [], _ => by
    show O.le K.zero (K.mul K.zero K.zero)
    exact congr_le K O rfl (by lib_ring) (O.le_refl K.zero)
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have h1 := psum_super j k l hl
    have c1 := O.mul_nonneg _ _ (pw_nonneg K O a ha j) (psum_nn K O k l hl)
    have c2 := O.mul_nonneg _ _ (pw_nonneg K O a ha k) (psum_nn K O j l hl)
    have h3 := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 (O.add_le_add _ _ _ _ c1 c2))
      (O.le_refl (pw K a (j + k)))
    show O.le (K.add (pw K a (j + k)) (psum K l (j + k)))
      (K.mul (K.add (pw K a j) (psum K l j)) (K.add (pw K a k) (psum K l k)))
    rw [pw_add_ K a j k] at h3 ⊢
    exact congr_le K O (by lib_ring) (by lib_ring) h3

end LibPsumSuper

#print axioms LibPsumSuper.psum_super

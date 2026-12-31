/-
  lib/PsumHH.lean — T46 shared library: power sums are dominated by complete homogeneous sums (nonnegative entries).

    pw_le_hstep   c ≥ 0, g ≥ 0, g 0 = 1 ⇒ c^k ≤ hstep c g k
    psum_le_hh    x_i ≥ 0, k ≥ 1 ⇒ p_k ≤ h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHLCnn

namespace LibPsumHH
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2

variable {R : Type} (K : CRing R) (O : ORing K)

theorem pw_le_hstep (c : R) (hc : O.le K.zero c) (g : Nat → R) (hg : ∀ k, O.le K.zero (g k)) (hg0 : g 0 = K.one) :
    ∀ k, O.le (pw K c k) (hstep K c g k)
  | 0 => by show O.le K.one (g 0); rw [hg0]; exact O.le_refl _
  | k + 1 => by
    show O.le (K.mul (pw K c k) c) (K.add (g (k + 1)) (K.mul c (hstep K c g k)))
    have h1 := O.mul_le_mul_right _ _ c (pw_le_hstep c hc g hg hg0 k) hc
    exact O.le_trans _ _ _ h1 (le_of_diff K O (hg (k + 1)) (by lib_ring))

/-- **p_k ≤ h_k** for nonnegative entries and k ≥ 1. -/
theorem psum_le_hh : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ k, O.le (psum K l (k + 1)) (hh K l (k + 1))
  | [], _, k => O.le_refl _
  | c :: l, hx, k => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    show O.le (K.add (pw K c (k + 1)) (psum K l (k + 1))) (K.add (hh K l (k + 1)) (K.mul c (hstep K c (hh K l) k)))
    have h1 := psum_le_hh l hl k
    have h2 := O.mul_le_mul_right _ _ c (pw_le_hstep K O c hc (hh K l) (hh_nn K O l hl) (hh_zero K l) k) hc
    exact congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ h1 (congr_le K O (show K.mul (pw K c k) c = pw K c (k + 1) from rfl) (by lib_ring) h2))

end LibPsumHH

#print axioms LibPsumHH.psum_le_hh

#print axioms LibPsumHH.pw_le_hstep

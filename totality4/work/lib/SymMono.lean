/-
  lib/SymMono.lean — T46 shared library: monotonicity of symmetric sums in the entries.

    LeL x y        0 ≤ x_i ≤ y_i entrywise (same length)
    esym_mono      LeL x y ⇒ e_k(x) ≤ e_k(y)
    hh_mono2       LeL x y ⇒ h_k(x) ≤ h_k(y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHIneq

namespace LibSymMono
open DetChain LibRing LibNewton YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2 LibEsymRev

variable {R : Type} (K : CRing R) (O : ORing K)

def LeL : List R → List R → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | a :: x, b :: y => O.le K.zero a ∧ O.le a b ∧ LeL x y

theorem LeL_nn_l : ∀ (x y : List R), LeL K O x y → ∀ a, List.Mem a x → O.le K.zero a
  | [], _, _, _, h => nomatch h
  | a :: x, b :: y, ⟨h0, _, hr⟩, c, hm => by
    cases hm with
    | head => exact h0
    | tail _ hm' => exact LeL_nn_l x y hr c hm'
  | _ :: _, [], h, _, _ => h.elim

theorem LeL_nn_r : ∀ (x y : List R), LeL K O x y → ∀ a, List.Mem a y → O.le K.zero a
  | _, [], _, _, h => nomatch h
  | a :: x, b :: y, ⟨h0, hab, hr⟩, c, hm => by
    cases hm with
    | head => exact O.le_trans _ _ _ h0 hab
    | tail _ hm' => exact LeL_nn_r x y hr c hm'
  | [], _ :: _, h, _, _ => h.elim

theorem esym_mono : ∀ (x y : List R), LeL K O x y → ∀ k, O.le (esym K x k) (esym K y k)
  | [], [], _, k => O.le_refl _
  | a :: x, b :: y, ⟨h0, hab, hr⟩, 0 => by rw [esym_zero, esym_zero]; exact O.le_refl _
  | a :: x, b :: y, ⟨h0, hab, hr⟩, k + 1 => by
    show O.le (K.add (esym K x (k + 1)) (K.mul a (esym K x k))) (K.add (esym K y (k + 1)) (K.mul b (esym K y k)))
    have hxn := esym_nn K O x (LeL_nn_l K O x y hr) k
    have hyn := esym_nn K O y (LeL_nn_r K O x y hr) k
    have t1 := O.mul_le_mul_right _ _ (esym K x k) hab hxn
    have t2 := O.mul_le_mul_right _ _ b (esym_mono x y hr k) (O.le_trans _ _ _ h0 hab)
    exact O.add_le_add _ _ _ _ (esym_mono x y hr (k + 1))
      (O.le_trans _ _ _ t1 (congr_le K O (by lib_ring) (by lib_ring) t2))
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem hstep_mono (a b : R) (h0 : O.le K.zero a) (hab : O.le a b) (g g' : Nat → R)
    (hg : ∀ k, O.le K.zero (g k)) (hgg : ∀ k, O.le (g k) (g' k)) : ∀ k, O.le (hstep K a g k) (hstep K b g' k)
  | 0 => hgg 0
  | k + 1 => by
    show O.le (K.add (g (k + 1)) (K.mul a (hstep K a g k))) (K.add (g' (k + 1)) (K.mul b (hstep K b g' k)))
    have hn := hstep_nn K O a h0 g hg k
    have t1 := O.mul_le_mul_right _ _ (hstep K a g k) hab hn
    have t2 := O.mul_le_mul_right _ _ b (hstep_mono a b h0 hab g g' hg hgg k) (O.le_trans _ _ _ h0 hab)
    exact O.add_le_add _ _ _ _ (hgg (k + 1)) (O.le_trans _ _ _ t1 (congr_le K O (by lib_ring) (by lib_ring) t2))

theorem hh_mono2 : ∀ (x y : List R), LeL K O x y → ∀ k, O.le (hh K x k) (hh K y k)
  | [], [], _, k => O.le_refl _
  | a :: x, b :: y, ⟨h0, hab, hr⟩, k =>
    hstep_mono K O a b h0 hab (hh K x) (hh K y) (hh_nn K O x (LeL_nn_l K O x y hr)) (hh_mono2 x y hr) k
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

end LibSymMono

#print axioms LibSymMono.esym_mono
#print axioms LibSymMono.hh_mono2

#print axioms LibSymMono.LeL_nn_l
#print axioms LibSymMono.LeL_nn_r
#print axioms LibSymMono.hstep_mono

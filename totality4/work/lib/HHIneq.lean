/-
  lib/HHIneq.lean — T46 shared library: elementary versus complete homogeneous sums for nonnegative entries.

    hh_nn       x_i ≥ 0 ⇒ h_k ≥ 0
    hh_mono     x_i ≥ 0, c ≥ 0 ⇒ h_k(l) ≤ h_k(c :: l)
    esym_le_hh  x_i ≥ 0 ⇒ e_k ≤ h_k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHBridge
import lib.EsymTP2

namespace LibHHIneq
open DetChain LibRing LibNewton LibHDual YMChain LibPascalLC LibEsymTP2 LibEsymRev

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hstep_nn (c : R) (hc : O.le K.zero c) (g : Nat → R) (hg : ∀ k, O.le K.zero (g k)) : ∀ k, O.le K.zero (hstep K c g k)
  | 0 => hg 0
  | k + 1 => nn_add K O (hg (k + 1)) (O.mul_nonneg _ _ hc (hstep_nn c hc g hg k))

theorem hh_nn : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ k, O.le K.zero (hh K l k)
  | [], _, 0 => LibLCHeat.zero_le_one K O
  | [], _, _ + 1 => O.le_refl _
  | c :: l, hx, k => hstep_nn K O c (hx c (List.Mem.head l)) (hh K l) (hh_nn l (fun x hm => hx x (List.Mem.tail c hm))) k

theorem hh_mono (c : R) (hc : O.le K.zero c) (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    ∀ k, O.le (hh K l k) (hh K (c :: l) k)
  | 0 => by rw [hh_zero, hh_zero]; exact O.le_refl _
  | k + 1 => by
    show O.le (hh K l (k + 1)) (K.add (hh K l (k + 1)) (K.mul c (hstep K c (hh K l) k)))
    exact le_of_diff K O (O.mul_nonneg _ _ hc (hstep_nn K O c hc (hh K l) (hh_nn K O l hx) k)) rfl

/-- **e_k ≤ h_k** for nonnegative entries. -/
theorem esym_le_hh : ∀ (l : List R), (∀ x, List.Mem x l → O.le K.zero x) → ∀ k, O.le (esym K l k) (hh K l k)
  | [], _, 0 => O.le_refl _
  | [], _, _ + 1 => O.le_refl _
  | c :: l, hx, 0 => by rw [esym_zero, hh_zero]; exact O.le_refl _
  | c :: l, hx, k + 1 => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    show O.le (K.add (esym K l (k + 1)) (K.mul c (esym K l k))) (K.add (hh K l (k + 1)) (K.mul c (hstep K c (hh K l) k)))
    have h1 := esym_le_hh l hl (k + 1)
    have h2 := esym_le_hh l hl k
    have h3 : O.le (hh K l k) (hstep K c (hh K l) k) := hh_mono K O c hc l hl k
    have h4 := O.mul_le_mul_right _ _ c (O.le_trans _ _ _ h2 h3) hc
    exact O.add_le_add _ _ _ _ h1 (congr_le K O (by lib_ring) (by lib_ring) h4)

end LibHHIneq

#print axioms LibHHIneq.hh_nn
#print axioms LibHHIneq.esym_le_hh

#print axioms LibHHIneq.hstep_nn
#print axioms LibHHIneq.hh_mono

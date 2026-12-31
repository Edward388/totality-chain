/-
  lib/HHProd.lean — T46 shared library: h_{a+b} ≤ h_a·h_b for nonnegative entries.

    hh_prod   x_i ≥ 0 ⇒ h_{a+b} ≤ h_a h_b
  With H = h(c :: l), H_{m+1} = h_{m+1} + c H_m: induction on the list, then on a:
    H_{a+1}H_{b+1} − H_{a+b+2} ≥ (h_{a+1}h_{b+1} − h_{a+b+2}) + c (H_a H_{b+1} − H_{a+b+1}) + c h_{a+1} H_b.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HHIneq

namespace LibHHProd
open DetChain LibRing YMChain LibPascalLC LibHDual LibHHIneq LibEsymTP2

variable {R : Type} (K : CRing R) (O : ORing K)

theorem hstep_prod (c : R) (hc : O.le K.zero c) (g : Nat → R) (hg : ∀ k, O.le K.zero (g k)) (hg0 : g 0 = K.one)
    (hgp : ∀ a b, O.le (g (a + b)) (K.mul (g a) (g b))) :
    ∀ a b, O.le (hstep K c g (a + b)) (K.mul (hstep K c g a) (hstep K c g b))
  | 0, b => by
    rw [Nat.zero_add]; show O.le _ (K.mul (g 0) _); rw [hg0]
    exact congr_le K O rfl (by lib_ring) (O.le_refl _)
  | a + 1, 0 => by
    rw [Nat.add_zero]; show O.le _ (K.mul _ (g 0)); rw [hg0]
    exact congr_le K O rfl (by lib_ring) (O.le_refl _)
  | a + 1, b + 1 => by
    have H := hstep_nn K O c hc g hg
    have ih := hstep_prod c hc g hg hg0 hgp a (b + 1)
    have hl := hgp (a + 1) (b + 1)
    rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 from Nat.succ_add a (b + 1)] at hl ⊢
    show O.le (K.add (g (a + (b + 1) + 1)) (K.mul c (hstep K c g (a + (b + 1)))))
      (K.mul (K.add (g (a + 1)) (K.mul c (hstep K c g a))) (K.add (g (b + 1)) (K.mul c (hstep K c g b))))
    have t1 := O.mul_le_mul_right _ _ c ih hc
    have t2 : O.le K.zero (K.mul (K.mul c (g (a + 1))) (hstep K c g b)) := O.mul_nonneg _ _ (O.mul_nonneg _ _ hc (hg _)) (H b)
    have s := O.add_le_add _ _ _ _ hl (O.add_le_add _ _ _ _ t1 t2)
    change O.le _ (K.add (K.mul (g (a + 1)) (g (b + 1)))
      (K.add (K.mul (K.mul (hstep K c g a) (K.add (g (b + 1)) (K.mul c (hstep K c g b)))) c) (K.mul (K.mul c (g (a + 1))) (hstep K c g b)))) at s
    exact congr_le K O (by lib_ring) (by lib_ring) (O.le_trans _ _ _ (congr_le K O (show K.add _ (K.add _ K.zero) = _ from rfl) rfl
      (O.le_refl _)) s)

/-- **h_{a+b} ≤ h_a h_b** for nonnegative entries. -/
theorem hh_prod : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ a b, O.le (hh K l (a + b)) (K.mul (hh K l a) (hh K l b))
  | [], _, 0, b => by rw [Nat.zero_add]; exact congr_le K O rfl (show hh K [] b = K.mul K.one (hh K [] b) by lib_ring) (O.le_refl _)
  | [], _, a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 from Nat.succ_add a b]
    exact congr_le K O (show K.zero = hh K [] (a + b + 1) from rfl) (show K.zero = K.mul (hh K [] (a + 1)) (hh K [] b) by show K.zero = K.mul K.zero _; lib_ring) (O.le_refl _)
  | c :: l, hx, a, b => hstep_prod K O c (hx c (List.Mem.head l)) (hh K l) (hh_nn K O l (fun x hm => hx x (List.Mem.tail c hm)))
      (hh_zero K l) (hh_prod l (fun x hm => hx x (List.Mem.tail c hm))) a b

end LibHHProd

#print axioms LibHHProd.hh_prod

#print axioms LibHHProd.hstep_prod

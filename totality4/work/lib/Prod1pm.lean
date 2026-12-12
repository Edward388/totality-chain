/-
  lib/Prod1pm.lean — T46 shared library: products Π(1 ± x_i).

    prod1p_app / prod1m_app   products over a concatenation (any commutative ring)
    prod1pm_le   0 ≤ x_i ≤ 1:  Π(1 − x_i) · Π(1 + x_i) ≤ 1
    prod1p_ge2   x_i ≥ 0:      1 + p_1 + e_2 ≤ Π(1 + x_i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Prod1pPow

namespace LibProd1pm
open DetChain LibRing LibNewton YMChain LibPascalLC LibEsymSumProd LibWeierstrass

variable {R : Type} (K : CRing R) (O : ORing K)

theorem prod1p_app (l2 : List R) : ∀ l1 : List R, prod1p K (l1 ++ l2) = K.mul (prod1p K l1) (prod1p K l2)
  | [] => by show prod1p K l2 = K.mul K.one (prod1p K l2); lib_ring
  | a :: l1 => by
    show K.mul (K.add K.one a) (prod1p K (l1 ++ l2)) = K.mul (K.mul (K.add K.one a) (prod1p K l1)) (prod1p K l2)
    rw [prod1p_app l2 l1]; lib_ring

theorem prod1m_app (l2 : List R) : ∀ l1 : List R, prod1m K (l1 ++ l2) = K.mul (prod1m K l1) (prod1m K l2)
  | [] => by show prod1m K l2 = K.mul K.one (prod1m K l2); lib_ring
  | a :: l1 => by
    show K.mul (sub K K.one a) (prod1m K (l1 ++ l2)) = K.mul (K.mul (sub K K.one a) (prod1m K l1)) (prod1m K l2)
    rw [prod1m_app l2 l1]; lib_ring

theorem prod1pm_le : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    O.le (K.mul (prod1m K l) (prod1p K l)) K.one
  | [], _ => by show O.le (K.mul K.one K.one) K.one; exact congr_le K O (by lib_ring) rfl (O.le_refl K.one)
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    have ih := prod1pm_le l hl
    have hq : O.le K.zero (K.mul (prod1m K l) (prod1p K l)) :=
      O.mul_nonneg _ _ (prod1m_nn K O l hl) (prod1p_nn K O l (fun x hm => (hl x hm).1))
    -- (1 − a²) Q ≤ Q ≤ 1
    have h1 := O.mul_le_mul_right _ _ _ (LibPsumCS.sq_nn_ K O a) hq
    have h2 : O.le (K.mul (prod1m K (a :: l)) (prod1p K (a :: l))) (K.mul (prod1m K l) (prod1p K l)) := by
      show O.le (K.mul (K.mul (sub K K.one a) (prod1m K l)) (K.mul (K.add K.one a) (prod1p K l))) _
      exact congr_le K O (by unfold sub; lib_ring) (by lib_ring)
        (O.add_le_add _ _ _ _ (O.le_refl (K.add (K.mul (prod1m K l) (prod1p K l))
          (K.neg (K.mul (K.mul a a) (K.mul (prod1m K l) (prod1p K l)))))) h1)
    exact O.le_trans _ _ _ h2 ih

theorem prod1p_ge2 : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (K.add (K.add K.one (psum K l 1)) (esym K l 2)) (prod1p K l)
  | [], _ => by
    show O.le (K.add (K.add K.one K.zero) K.zero) K.one
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.one)
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have ih := prod1p_ge2 l hl
    have h1 := O.mul_le_mul_right _ _ _ ih (LibProd1pPow.one_add_nn K O a ha)
    have he := LibEsymTP2.esym_nn K O l hl 2
    have hc := O.mul_nonneg _ _ ha he
    show O.le (K.add (K.add K.one (K.add (K.mul K.one a) (psum K l 1))) (K.add (esym K l 2) (K.mul a (esym K l 1))))
      (K.mul (K.add K.one a) (prod1p K l))
    rw [LibEsym2Var.esym1_psum K l]
    exact O.le_trans _ _ _
      (congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _
        (O.le_refl (K.add (K.add K.one (K.add a (psum K l 1))) (K.add (esym K l 2) (K.mul a (psum K l 1))))) hc) : O.le _ (K.add (K.add (K.add K.one (K.add a (psum K l 1))) (K.add (esym K l 2) (K.mul a (psum K l 1)))) (K.mul a (esym K l 2))))
      (congr_le K O (by lib_ring) (by lib_ring) h1)

end LibProd1pm

#print axioms LibProd1pm.prod1p_app
#print axioms LibProd1pm.prod1m_app
#print axioms LibProd1pm.prod1pm_le
#print axioms LibProd1pm.prod1p_ge2

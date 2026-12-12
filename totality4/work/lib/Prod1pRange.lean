/-
  lib/Prod1pRange.lean — T46 shared library: Π (1 + x_i) between the extreme entries.

    prod1p_range   0 ≤ m ≤ x_i ≤ M:  (1 + m)^n ≤ Π (1 + x_i) ≤ (1 + M)^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Prod1pPow

namespace LibProd1pRange
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibEsymSumProd LibWeierstrass LibProd1pPow

variable {R : Type} (K : CRing R) (O : ORing K)

theorem prod1p_range (m M : R) (hm : O.le K.zero m) : ∀ l : List R, (∀ x, List.Mem x l → O.le m x ∧ O.le x M) →
    O.le (pw K (K.add K.one m) l.length) (prod1p K l) ∧ O.le (prod1p K l) (pw K (K.add K.one M) l.length)
  | [], _ => ⟨O.le_refl _, O.le_refl _⟩
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le m x ∧ O.le x M := fun x hh => hx x (List.Mem.tail a hh)
    have ih := prod1p_range m M hm l hl
    have ha0 : O.le K.zero a := O.le_trans _ _ _ hm ha.1
    have hM0 : O.le K.zero M := O.le_trans _ _ _ ha0 ha.2
    have hP := prod1p_nn K O l (fun x hh => O.le_trans _ _ _ hm (hl x hh).1)
    have h1m : O.le (K.add K.one m) (K.add K.one a) := O.add_le_add _ _ _ _ (O.le_refl K.one) ha.1
    have h1M : O.le (K.add K.one a) (K.add K.one M) := O.add_le_add _ _ _ _ (O.le_refl K.one) ha.2
    constructor
    · have s1 := O.mul_le_mul_right _ _ _ ih.1 (one_add_nn K O m hm)
      have s2 := O.mul_le_mul_right _ _ _ h1m hP
      show O.le (K.mul (pw K (K.add K.one m) l.length) (K.add K.one m)) (K.mul (K.add K.one a) (prod1p K l))
      exact O.le_trans _ _ _ s1 (congr_le K O (by lib_ring) rfl s2)
    · have s1 := O.mul_le_mul_right _ _ _ h1M hP
      have s2 := O.mul_le_mul_right _ _ _ ih.2 (one_add_nn K O M hM0)
      show O.le (K.mul (K.add K.one a) (prod1p K l)) (K.mul (pw K (K.add K.one M) l.length) (K.add K.one M))
      exact O.le_trans _ _ _ s1 (congr_le K O (by lib_ring) rfl s2)

end LibProd1pRange

#print axioms LibProd1pRange.prod1p_range

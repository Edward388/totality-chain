/-
  lib/Weierstrass.lean — T46 shared library: Weierstrass product inequalities (ordered ring).

    prod1p_ge     x_i ≥ 0:       1 + p_1 ≤ Π (1 + x_i)
    prod1m_ge     0 ≤ x_i ≤ 1:   1 − p_1 ≤ Π (1 − x_i)
    prod1m_nn     0 ≤ x_i ≤ 1:   0 ≤ Π (1 − x_i)
    prod1p_sub    x_i ≥ 0, S ⊑ l:  Π_S (1 + x) ≤ Π_l (1 + x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSumProd
import lib.PsumBasic

namespace LibWeierstrass
open DetChain LibRing LibNewton YMChain LibPascalLC LibEsymSumProd

variable {R : Type} (K : CRing R) (O : ORing K)

def prod1m : List R → R
  | [] => K.one
  | a :: l => K.mul (sub K K.one a) (prod1m l)

theorem prod1p_ge : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) →
    O.le (K.add K.one (psum K l 1)) (prod1p K l)
  | [], _ => by
    show O.le (K.add K.one K.zero) K.one
    exact congr_le K O (by lib_ring) rfl (O.le_refl K.one)
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    have ih := prod1p_ge l hl
    have h1p : O.le K.zero (K.add K.one a) :=
      congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) ha)
    have h1 := O.mul_le_mul_right _ _ _ ih h1p
    have h2 := O.mul_nonneg _ _ ha (LibPsumBasic.psum_nn K O 1 l hl)
    show O.le (K.add K.one (K.add (K.mul K.one a) (psum K l 1))) (K.mul (K.add K.one a) (prod1p K l))
    exact O.le_trans _ _ _
      (congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.le_refl (K.add K.one (K.add a (psum K l 1)))) h2))
      (congr_le K O (by lib_ring) (by lib_ring) h1)

theorem prod1m_nn : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) → O.le K.zero (prod1m K l)
  | [], _ => LibLCHeat.zero_le_one K O
  | a :: l, hx => O.mul_nonneg _ _ (LibChebPow.sub_nn K O (hx a (List.Mem.head l)).2)
      (prod1m_nn l (fun x hm => hx x (List.Mem.tail a hm)))

theorem prod1m_ge : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    O.le (sub K K.one (psum K l 1)) (prod1m K l)
  | [], _ => by
    show O.le (sub K K.one K.zero) K.one
    exact congr_le K O (by unfold sub; lib_ring) rfl (O.le_refl K.one)
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    have ih := prod1m_ge l hl
    have h1 := O.mul_le_mul_right _ _ _ ih (LibChebPow.sub_nn K O ha.2)
    have hp : O.le K.zero (psum K l 1) := LibPsumBasic.psum_nn K O 1 l (fun x hm => (hl x hm).1)
    have h2 := O.mul_nonneg _ _ ha.1 hp
    show O.le (sub K K.one (K.add (K.mul K.one a) (psum K l 1))) (K.mul (sub K K.one a) (prod1m K l))
    exact O.le_trans _ _ _
      (congr_le K O (by lib_ring) rfl
        (O.add_le_add _ _ _ _ (O.le_refl (sub K K.one (K.add a (psum K l 1)))) h2))
      (congr_le K O (by unfold sub; lib_ring) (by lib_ring) h1)

theorem prod1p_nn : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → O.le K.zero (prod1p K l)
  | [], _ => LibLCHeat.zero_le_one K O
  | a :: l, hx => O.mul_nonneg _ _
      (congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) (hx a (List.Mem.head l))))
      (prod1p_nn l (fun x hm => hx x (List.Mem.tail a hm)))

theorem prod1p_le_cons (a : R) (ha : O.le K.zero a) (l : List R) (hl : ∀ x, List.Mem x l → O.le K.zero x) :
    O.le (prod1p K l) (prod1p K (a :: l)) := by
  have h2 := O.mul_le_mul_right _ _ _ ha (prod1p_nn K O l hl)
  show O.le (prod1p K l) (K.mul (K.add K.one a) (prod1p K l))
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ (O.le_refl (prod1p K l)) h2)

theorem prod1p_cons_mono (a : R) (ha : O.le K.zero a) (l1 l2 : List R) (h : O.le (prod1p K l1) (prod1p K l2)) :
    O.le (prod1p K (a :: l1)) (prod1p K (a :: l2)) := by
  have h1p : O.le K.zero (K.add K.one a) :=
    congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (LibLCHeat.zero_le_one K O) ha)
  show O.le (K.mul (K.add K.one a) (prod1p K l1)) (K.mul (K.add K.one a) (prod1p K l2))
  exact congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ h h1p)

theorem prod1p_sub {S l : List R} (h : List.Sublist S l) :
    (∀ x, List.Mem x l → O.le K.zero x) → O.le (prod1p K S) (prod1p K l) := by
  induction h with
  | slnil => intro _; exact O.le_refl _
  | cons a _ ih =>
    intro hx
    have hl : ∀ x, List.Mem x _ → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    exact O.le_trans _ _ _ (ih hl) (prod1p_le_cons K O a (hx a (List.Mem.head _)) _ hl)
  | cons_cons a _ ih =>
    intro hx
    have hl : ∀ x, List.Mem x _ → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    exact prod1p_cons_mono K O a (hx a (List.Mem.head _)) _ _ (ih hl)

end LibWeierstrass

#print axioms LibWeierstrass.prod1p_ge
#print axioms LibWeierstrass.prod1m_nn
#print axioms LibWeierstrass.prod1m_ge
#print axioms LibWeierstrass.prod1p_sub

#print axioms LibWeierstrass.prod1p_nn
#print axioms LibWeierstrass.prod1p_le_cons
#print axioms LibWeierstrass.prod1p_cons_mono

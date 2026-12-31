/-
  lib/AltProd.lean — T46 shared library: alternating and partial sums of e_k against the products.

    alt_prod        Σ_{k ≤ n} (−1)^k e_k = Π (1 − x_i)          (any commutative ring)
    prod1p_neg      Π (1 + (−x_i)) = Π (1 − x_i)
    esumTo_le       x_i ≥ 0:  Σ_{k ≤ N} e_k ≤ Π (1 + x_i)  for every N
    prod1m_sub      0 ≤ x_i ≤ 1, S ⊑ l:  Π_l (1 − x) ≤ Π_S (1 − x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Bonferroni
import lib.Prod1pPow

namespace LibAltProd
open DetChain LibRing LibNewton YMChain LibPascalLC LibEsymSumProd LibWeierstrass LibBonferroni

variable {R : Type} (K : CRing R) (O : ORing K)

theorem alt_prod : ∀ l : List R, alt K l l.length = prod1m K l
  | [] => rfl
  | a :: l => by
    show alt K (a :: l) (l.length + 1) = K.mul (sub K K.one a) (prod1m K l)
    rw [alt_cons K a l l.length, ← alt_prod l]
    show K.add (K.add (alt K l l.length) (K.mul (sgn K (l.length + 1)) (esym K l (l.length + 0 + 1))))
      (K.neg (K.mul a (alt K l l.length))) = K.mul (sub K K.one a) (alt K l l.length)
    rw [esym_beyond K l 0]; unfold sub; lib_ring

theorem prod1p_neg : ∀ l : List R, prod1p K (l.map K.neg) = prod1m K l
  | [] => rfl
  | a :: l => by
    show K.mul (K.add K.one (K.neg a)) (prod1p K (l.map K.neg)) = K.mul (sub K K.one a) (prod1m K l)
    rw [prod1p_neg l]; rfl

theorem esumTo_nil : ∀ N, esumTo K ([] : List R) N = K.one
  | 0 => rfl
  | N + 1 => by
    show K.add (esumTo K [] N) K.zero = K.one
    rw [esumTo_nil N]; lib_ring

theorem esumTo_le : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ N, O.le (esumTo K l N) (prod1p K l)
  | [], _ => fun N => by rw [esumTo_nil K N]; exact O.le_refl _
  | a :: l, hx => by
    have ha := hx a (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail a hm)
    intro N
    cases N with
    | zero =>
      have h := prod1p_ge K O (a :: l) hx
      have hp := LibPsumBasic.psum_nn K O 1 (a :: l) hx
      show O.le K.one (prod1p K (a :: l))
      exact O.le_trans _ _ _ (congr_le K O (by lib_ring) rfl (O.add_le_add _ _ _ _ (O.le_refl K.one) hp)) h
    | succ N =>
      rw [esumTo_cons K a l N]
      have m : O.le (K.mul a (esumTo K l N)) (K.mul a (prod1p K l)) :=
        congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ (esumTo_le l hl N) ha)
      have s := O.add_le_add _ _ _ _ (esumTo_le l hl (N + 1)) m
      show O.le _ (K.mul (K.add K.one a) (prod1p K l))
      exact congr_le K O rfl (by lib_ring) s

theorem prod1m_le_cons (a : R) (ha : O.le K.zero a) (l : List R) (hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) :
    O.le (prod1m K (a :: l)) (prod1m K l) := by
  have t := O.mul_nonneg _ _ ha (prod1m_nn K O l hl)
  show O.le (K.mul (sub K K.one a) (prod1m K l)) (prod1m K l)
  exact congr_le K O (by unfold sub; lib_ring) (by lib_ring)
    (O.add_le_add _ _ _ _ (O.le_refl (K.add (prod1m K l) (K.neg (K.mul a (prod1m K l))))) t)

theorem prod1m_cons_mono (a : R) (ha : O.le a K.one) (l1 l2 : List R) (h : O.le (prod1m K l2) (prod1m K l1)) :
    O.le (prod1m K (a :: l2)) (prod1m K (a :: l1)) := by
  show O.le (K.mul (sub K K.one a) (prod1m K l2)) (K.mul (sub K K.one a) (prod1m K l1))
  exact congr_le K O (by lib_ring) (by lib_ring) (O.mul_le_mul_right _ _ _ h (LibChebPow.sub_nn K O ha))

theorem prod1m_sub {S l : List R} (h : List.Sublist S l) :
    (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) → O.le (prod1m K l) (prod1m K S) := by
  induction h with
  | slnil => intro _; exact O.le_refl _
  | cons a _ ih =>
    intro hx
    have hl : ∀ x, List.Mem x _ → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    exact O.le_trans _ _ _ (prod1m_le_cons K O a (hx a (List.Mem.head _)).1 _ hl) (ih hl)
  | cons_cons a _ ih =>
    intro hx
    have hl : ∀ x, List.Mem x _ → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    exact prod1m_cons_mono K O a (hx a (List.Mem.head _)).2 _ _ (ih hl)

end LibAltProd

#print axioms LibAltProd.alt_prod
#print axioms LibAltProd.prod1p_neg
#print axioms LibAltProd.esumTo_le
#print axioms LibAltProd.prod1m_sub

#print axioms LibAltProd.esumTo_nil
#print axioms LibAltProd.prod1m_le_cons
#print axioms LibAltProd.prod1m_cons_mono

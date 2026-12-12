/-
  lib/Bonferroni.lean — T46 shared library: Bonferroni inequalities for Π (1 − x_i) (ordered ring).

    sgn, alt      alt l N = Σ_{k ≤ N} (−1)^k e_k(l)
    alt_nil       alt [] N = 1
    alt_cons      alt (a :: l) (N + 1) = alt l (N + 1) − a · alt l N        (any commutative ring)
    bonferroni    0 ≤ x_i ≤ 1:  alt l (2N + 1) ≤ Π (1 − x_i) ≤ alt l (2N)
                  (N = 0: 1 − p_1 ≤ Π(1 − x) ≤ 1;  N = 1: Π(1 − x) ≤ 1 − p_1 + e_2, …)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Weierstrass

namespace LibBonferroni
open DetChain LibRing LibNewton YMChain LibPascalLC LibWeierstrass

variable {R : Type} (K : CRing R) (O : ORing K)

def sgn : Nat → R
  | 0 => K.one
  | k + 1 => K.neg (sgn k)

def alt (l : List R) : Nat → R
  | 0 => esym K l 0
  | N + 1 => K.add (alt l N) (K.mul (sgn K (N + 1)) (esym K l (N + 1)))

theorem alt_nil : ∀ N, alt K ([] : List R) N = K.one
  | 0 => rfl
  | N + 1 => by
    show K.add (alt K [] N) (K.mul (sgn K (N + 1)) K.zero) = K.one
    rw [alt_nil N]; lib_ring

theorem alt_cons (a : R) (l : List R) : ∀ N, alt K (a :: l) (N + 1) = K.add (alt K l (N + 1)) (K.neg (K.mul a (alt K l N)))
  | 0 => by
    show K.add K.one (K.mul (K.neg K.one) (K.add (esym K l 1) (K.mul a (esym K l 0)))) =
      K.add (K.add (esym K l 0) (K.mul (K.neg K.one) (esym K l 1))) (K.neg (K.mul a (esym K l 0)))
    rw [LibEsym2Var.esym_zero_ K l]; lib_ring
  | N + 1 => by
    show K.add (alt K (a :: l) (N + 1)) (K.mul (K.neg (sgn K (N + 1))) (K.add (esym K l (N + 2)) (K.mul a (esym K l (N + 1))))) =
      K.add (K.add (alt K l (N + 1)) (K.mul (K.neg (sgn K (N + 1))) (esym K l (N + 2))))
        (K.neg (K.mul a (K.add (alt K l N) (K.mul (sgn K (N + 1)) (esym K l (N + 1))))))
    rw [alt_cons a l N]; lib_ring

theorem bonferroni : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one) →
    ∀ N, O.le (alt K l (N + N + 1)) (prod1m K l) ∧ O.le (prod1m K l) (alt K l (N + N))
  | [], _, N => by
    rw [alt_nil K, alt_nil K]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | a :: l, hx, N => by
    have ha := (hx a (List.Mem.head l)).1
    have hl : ∀ x, List.Mem x l → O.le K.zero x ∧ O.le x K.one := fun x hm => hx x (List.Mem.tail a hm)
    have ih := bonferroni l hl
    have hP := prod1m_nn K O l hl
    have hPc : prod1m K (a :: l) = K.mul (sub K K.one a) (prod1m K l) := rfl
    constructor
    · -- lower bound
      rw [alt_cons K a l (N + N), hPc]
      have h1 := (ih N).1
      have h2 := O.mul_le_mul_right _ _ _ (ih N).2 ha
      have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2)
        (O.le_refl (K.neg (K.add (K.mul (prod1m K l) a) (K.mul (alt K l (N + N)) a))))
      exact congr_le K O (by lib_ring) (by unfold sub; lib_ring) s
    · cases N with
      | zero =>
        have h0 : O.le (prod1m K l) K.one := by
          have := (ih 0).2
          rw [show alt K l (0 + 0) = K.one from LibEsym2Var.esym_zero_ K l] at this
          exact this
        rw [hPc]
        show O.le _ K.one
        have t := O.mul_nonneg _ _ ha hP
        have s := O.add_le_add _ _ _ _ h0 t
        exact congr_le K O (by unfold sub; lib_ring) (by lib_ring)
          (O.add_le_add _ _ _ _ s (O.le_refl (K.neg (K.mul a (prod1m K l)))))
      | succ M =>
        show O.le (prod1m K (a :: l)) (alt K (a :: l) (M + 1 + M + 1))
        rw [alt_cons K a l (M + 1 + M), hPc, LibPsumRatio.add_one_comm M M]
        have h1 : O.le (prod1m K l) (alt K l (M + M + 1 + 1)) := by
          have := (ih (M + 1)).2
          rw [show M + 1 + (M + 1) = M + M + 1 + 1 from congrArg Nat.succ (LibPsumRatio.add_one_comm M M)] at this
          exact this
        have h2 := O.mul_le_mul_right _ _ _ (ih M).1 ha
        have s := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ h1 h2)
          (O.le_refl (K.neg (K.add (K.mul (alt K l (M + M + 1)) a) (K.mul (prod1m K l) a))))
        exact congr_le K O (by unfold sub; lib_ring) (by lib_ring) s

end LibBonferroni

#print axioms LibBonferroni.alt_nil
#print axioms LibBonferroni.alt_cons
#print axioms LibBonferroni.bonferroni

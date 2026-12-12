/-
  lib/EsymProd.lean — T46 shared library: products of elementary symmetric sums of nonnegative numbers.

    esym_prod   x_i ≥ 0 ⇒ C(a+b, a)·e_{a+b} ≤ e_a·e_b
  Induction on the list: the defect D(a,b) = e_ae_b − C(a+b,a)e_{a+b} satisfies
    D'(a+1,b+1) = D(a+1,b+1) + c·(D(a,b+1) + D(a+1,b)) + c²·e_ae_b      (Pascal).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTP2
import lib.RingZ

namespace LibEsymProd
open DetChain LibRing YMChain LibPascalLC LibNewton LibEsymRev LibEsymTP2 LibBinom

variable {R : Type} (K : CRing R) (O : ORing K)

def D (l : List R) (a b : Nat) : R :=
  K.add (K.mul (esym K l a) (esym K l b)) (K.neg (K.mul (castN K (C (a + b) a)) (esym K l (a + b))))

theorem D_nn : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ a b, O.le K.zero (D K l a b)
  | l, _, 0, b => by
    have e : D K l 0 b = K.zero := by
      unfold D; rw [esym_zero, Nat.zero_add, C_zero_right]; show K.add _ (K.neg (K.mul (K.add K.one K.zero) _)) = _; lib_ring
    rw [e]; exact O.le_refl _
  | l, _, a + 1, 0 => by
    have e : D K l (a + 1) 0 = K.zero := by
      unfold D; rw [esym_zero, Nat.add_zero, LibFermat.C_self]; show K.add _ (K.neg (K.mul (K.add K.one K.zero) _)) = _; lib_ring
    rw [e]; exact O.le_refl _
  | [], _, a + 1, b + 1 => by
    have e : D K [] (a + 1) (b + 1) = K.zero := by
      show K.add (K.mul K.zero K.zero) (K.neg (K.mul _ (esym K [] (a + 1 + (b + 1))))) = K.zero
      rw [show a + 1 + (b + 1) = (a + 1 + b) + 1 from rfl]
      show K.add (K.mul K.zero K.zero) (K.neg (K.mul _ K.zero)) = K.zero; lib_ring
    rw [e]; exact O.le_refl _
  | c :: l, hx, a + 1, b + 1 => by
    have hc := hx c (List.Mem.head l)
    have hl : ∀ x, List.Mem x l → O.le K.zero x := fun x hm => hx x (List.Mem.tail c hm)
    have d1 := D_nn l hl (a + 1) (b + 1)
    have d2 := D_nn l hl a (b + 1)
    have d3 := D_nn l hl (a + 1) b
    have hab := O.mul_nonneg _ _ (esym_nn K O l hl a) (esym_nn K O l hl b)
    have hp : castN K (C (a + b + 2) (a + 1)) = K.add (castN K (C (a + b + 1) a)) (castN K (C (a + b + 1) (a + 1))) := by
      rw [show a + b + 2 = (a + b + 1) + 1 from rfl, pascal, LibRingZ.castN_add']
    unfold D at d1 d2 d3 ⊢
    rw [show a + 1 + (b + 1) = a + b + 2 from (Nat.succ_add a (b + 1)).trans rfl] at d1 ⊢
    rw [show a + (b + 1) = a + b + 1 from rfl] at d2
    rw [show a + 1 + b = a + b + 1 from Nat.succ_add a b] at d3
    show O.le K.zero (K.add (K.mul (K.add (esym K l (a + 1)) (K.mul c (esym K l a))) (K.add (esym K l (b + 1)) (K.mul c (esym K l b))))
      (K.neg (K.mul (castN K (C (a + b + 2) (a + 1))) (K.add (esym K l (a + b + 2)) (K.mul c (esym K l (a + b + 1)))))))
    rw [hp]
    rw [hp] at d1
    have hsum := nn_add K O d1 (nn_add K O (O.mul_nonneg _ _ hc (nn_add K O d2 d3)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hc hc) hab))
    exact congr_le K O rfl (by lib_ring) hsum

/-- **C(a+b, a)·e_{a+b} ≤ e_a·e_b** for nonnegative entries. -/
theorem esym_prod (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (a b : Nat) :
    O.le (K.mul (castN K (C (a + b) a)) (esym K l (a + b))) (K.mul (esym K l a) (esym K l b)) :=
  le_of_diff K O (D_nn K O l hx a b) (by unfold D; lib_ring)

end LibEsymProd

#print axioms LibEsymProd.D_nn
#print axioms LibEsymProd.esym_prod

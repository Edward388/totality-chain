/-
  lib/EsymE1.lean — T46 shared library: e_1 e_k ≥ (k+1) e_{k+1} and k! e_k ≤ e_1^k for nonnegative numbers (every n).

    D_step     D_k(x :: l) = D_k(l) + x·D_{k−1}(l) + x²·e_{k−1}(l),   D_k = e_1 e_k − (k+1) e_{k+1}
    e1_ek      x_i ≥ 0 ⇒ (k+1)·e_{k+1} ≤ e_1·e_k
    fact_ek    x_i ≥ 0 ⇒ k!·e_k ≤ e_1^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymTP2
import lib.MaclaurinN

namespace LibEsymE1
open DetChain LibRing YMChain LibPascalLC LibNewton LibEsymRev LibEsymTP2 LibMaclaurinN

variable {R : Type} (K : CRing R) (O : ORing K)

def D (l : List R) (k : Nat) : R := K.add (K.mul (esym K l 1) (esym K l (k + 1))) (K.neg (K.mul (castN K (k + 2)) (esym K l (k + 2))))

theorem D_nn : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ k, O.le K.zero (D K l k)
  | [], _, k => by
    have e : D K [] k = K.zero := by
      show K.add (K.mul K.zero K.zero) (K.neg (K.mul (castN K (k + 2)) K.zero)) = K.zero; lib_ring
    rw [e]; exact O.le_refl _
  | x :: l, hx, k => by
    have hx0 := hx x (List.Mem.head l)
    have hl : ∀ y, List.Mem y l → O.le K.zero y := fun y hy => hx y (List.Mem.tail x hy)
    have hnn := esym_nn K O l hl
    have e0 : esym K l 0 = K.one := esym_zero K l
    cases k with
    | zero =>
      -- D_0(x::l) = D_0(l) + x·(e_1 − e_1·1 ... ) : direct
      have d0 : D K l 0 = K.add (K.mul (esym K l 1) (esym K l 1)) (K.neg (K.mul (castN K 2) (esym K l 2))) := rfl
      have e : D K (x :: l) 0 = K.add (D K l 0) (K.mul (K.mul x x) K.one) := by
        show K.add (K.mul (K.add (esym K l 1) (K.mul x (esym K l 0))) (K.add (esym K l 1) (K.mul x (esym K l 0))))
          (K.neg (K.mul (castN K 2) (K.add (esym K l 2) (K.mul x (esym K l 1))))) = _
        rw [d0, e0]
        show _ = K.add (K.add _ (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) _))) _
        show K.add _ (K.neg (K.mul (K.add K.one (K.add K.one K.zero)) _)) = _
        lib_ring
      rw [e]
      exact nn_add K O (D_nn l hl 0) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx0 hx0) (LibLCHeat.zero_le_one K O))
    | succ k' =>
      have dk : D K l (k' + 1) = K.add (K.mul (esym K l 1) (esym K l (k' + 2))) (K.neg (K.mul (castN K (k' + 3)) (esym K l (k' + 3)))) := rfl
      have dk' : D K l k' = K.add (K.mul (esym K l 1) (esym K l (k' + 1))) (K.neg (K.mul (castN K (k' + 2)) (esym K l (k' + 2)))) := rfl
      have e : D K (x :: l) (k' + 1) = K.add (D K l (k' + 1)) (K.add (K.mul x (D K l k')) (K.mul (K.mul x x) (esym K l (k' + 1)))) := by
        show K.add (K.mul (K.add (esym K l 1) (K.mul x (esym K l 0))) (K.add (esym K l (k' + 2)) (K.mul x (esym K l (k' + 1)))))
          (K.neg (K.mul (castN K (k' + 3)) (K.add (esym K l (k' + 3)) (K.mul x (esym K l (k' + 2)))))) = _
        rw [dk, dk', e0]
        show K.add _ (K.neg (K.mul (K.add K.one (castN K (k' + 2))) _)) = K.add (K.add _ (K.neg (K.mul (K.add K.one (castN K (k' + 2))) _))) _
        lib_ring
      rw [e]
      exact nn_add K O (D_nn l hl (k' + 1)) (nn_add K O (O.mul_nonneg _ _ hx0 (D_nn l hl k'))
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx0 hx0) (hnn _)))

/-- **(k+1)·e_{k+1} ≤ e_1·e_k** for nonnegative entries. -/
theorem e1_ek (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (K.mul (castN K (k + 2)) (esym K l (k + 2))) (K.mul (esym K l 1) (esym K l (k + 1))) :=
  le_of_diff K O (D_nn K O l hx k) (by unfold D; lib_ring)

theorem e1_ek_all (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    ∀ k, O.le (K.mul (castN K (k + 1)) (esym K l (k + 1))) (K.mul (esym K l 1) (esym K l k))
  | 0 => congr_le K O (show esym K l 1 = K.mul (castN K 1) (esym K l 1) by show _ = K.mul (K.add K.one K.zero) _; lib_ring)
      (show esym K l 1 = K.mul (esym K l 1) (esym K l 0) by rw [esym_zero]; lib_ring) (O.le_refl _)
  | k + 1 => e1_ek K O l hx k

theorem fct_nn : ∀ k, O.le K.zero (fct K k)
  | 0 => LibLCHeat.zero_le_one K O
  | k + 1 => O.mul_nonneg _ _ (fct_nn k) (LibLCHeat.castN_nonneg K O (k + 1))

/-- **k!·e_k ≤ e_1^k** for nonnegative entries. -/
theorem fact_ek (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) :
    ∀ k, O.le (K.mul (fct K k) (esym K l k)) (pw K (esym K l 1) k)
  | 0 => congr_le K O (show K.one = K.mul (fct K 0) (esym K l 0) by show K.one = K.mul K.one (esym K l 0); rw [esym_zero]; lib_ring)
      rfl (O.le_refl K.one)
  | k + 1 => by
    have ih := fact_ek l hx k
    have h1 := O.mul_le_mul_right _ _ (esym K l 1) ih (esym_nn K O l hx 1)
    have h2 := O.mul_le_mul_right _ _ (fct K k) (e1_ek_all K O l hx k) (fct_nn K O k)
    have h3 := O.le_trans _ _ _ (congr_le K O rfl (by lib_ring) h2) h1
    exact congr_le K O (show K.mul (K.mul (castN K (k + 1)) (esym K l (k + 1))) (fct K k) = K.mul (K.mul (fct K k) (castN K (k + 1))) (esym K l (k + 1)) by lib_ring)
      (show K.mul (pw K (esym K l 1) k) (esym K l 1) = pw K (esym K l 1) (k + 1) from rfl) h3

end LibEsymE1

#print axioms LibEsymE1.D_nn
#print axioms LibEsymE1.e1_ek
#print axioms LibEsymE1.fact_ek

#print axioms LibEsymE1.e1_ek_all
#print axioms LibEsymE1.fct_nn

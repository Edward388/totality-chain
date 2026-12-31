/-
  lib/EsymTP2.lean — T46 shared library: elementary symmetric sums of nonnegative numbers form a TP2 sequence (every n).

    tp2        x_i ≥ 0 ⇒ e_a e_{b+2} ≤ e_{a+1} e_{b+1} for all a ≤ b   (ordered commutative ring)
    esym_lc    x_i ≥ 0 ⇒ e_k e_{k+2} ≤ e_{k+1}²                          (log-concavity, the case a = b)
  Proof by induction on the list: with e'_j = e_j + x e_{j−1},
    T'(a'+1, b) = T(a'+1, b) + x (T(a'+1, b−1) + T(a', b)) + x² T(a', b−1),   T(a, b) = e_{a+1}e_{b+1} − e_a e_{b+2}.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymRev
import lib.PascalLC
import lib.LCHeat

namespace LibEsymTP2
open DetChain LibRing YMChain LibPascalLC LibNewton LibEsymRev

variable {R : Type} (K : CRing R) (O : ORing K)

theorem nn_add {a b : R} (ha : O.le K.zero a) (hb : O.le K.zero b) : O.le K.zero (K.add a b) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ ha hb)

/-- From 0 ≤ d and an identity R = L + d, conclude L ≤ R. -/
theorem le_of_diff {L Rr d : R} (hd : O.le K.zero d) (h : Rr = K.add L d) : O.le L Rr :=
  congr_le K O (show K.add L K.zero = L by lib_ring) h.symm (O.add_le_add _ _ _ _ (O.le_refl L) hd)

def T (l : List R) (a b : Nat) : R :=
  K.add (K.mul (esym K l (a + 1)) (esym K l (b + 1))) (K.neg (K.mul (esym K l a) (esym K l (b + 2))))

theorem esym_nn : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ j, O.le K.zero (esym K l j)
  | [], _, 0 => LibLCHeat.zero_le_one K O
  | [], _, _ + 1 => O.le_refl _
  | _ :: _, _, 0 => LibLCHeat.zero_le_one K O
  | x :: l, hx, j + 1 => by
    have hl : ∀ y, List.Mem y l → O.le K.zero y := fun y hy => hx y (List.Mem.tail x hy)
    rw [esym_cons']
    exact nn_add K O (esym_nn l hl (j + 1)) (O.mul_nonneg _ _ (hx x (List.Mem.head l)) (esym_nn l hl j))

theorem tp2_T : ∀ l : List R, (∀ x, List.Mem x l → O.le K.zero x) → ∀ a b, a ≤ b → O.le K.zero (T K l a b)
  | [], _, a, b, _ => by
    have e : T K [] a b = K.zero := by
      show K.add (K.mul (esym K [] (a + 1)) (esym K [] (b + 1))) (K.neg (K.mul (esym K [] a) K.zero)) = K.zero
      show K.add (K.mul K.zero K.zero) (K.neg (K.mul (esym K [] a) K.zero)) = K.zero
      lib_ring
    rw [e]; exact O.le_refl _
  | x :: l, hx, a, b, hab => by
    have hx0 := hx x (List.Mem.head l)
    have hl : ∀ y, List.Mem y l → O.le K.zero y := fun y hy => hx y (List.Mem.tail x hy)
    have IH := tp2_T l hl
    have hnn := esym_nn K O l hl
    have e0 : esym K l 0 = K.one := esym_zero K l
    cases a with
    | zero =>
      have t0 : T K l 0 b = K.add (K.mul (esym K l 1) (esym K l (b + 1))) (K.neg (K.mul (esym K l 0) (esym K l (b + 2)))) := rfl
      have e : T K (x :: l) 0 b = K.add (T K l 0 b) (K.add (K.mul x (K.mul (esym K l 1) (esym K l b))) (K.mul (K.mul x x) (esym K l b))) := by
        show K.add (K.mul (K.add (esym K l 1) (K.mul x (esym K l 0))) (K.add (esym K l (b + 1)) (K.mul x (esym K l b))))
          (K.neg (K.mul K.one (K.add (esym K l (b + 2)) (K.mul x (esym K l (b + 1)))))) = _
        rw [t0, e0]; lib_ring
      rw [e]
      exact nn_add K O (IH 0 b (Nat.zero_le _)) (nn_add K O (O.mul_nonneg _ _ hx0 (O.mul_nonneg _ _ (hnn 1) (hnn b)))
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx0 hx0) (hnn b)))
    | succ a' =>
      cases b with
      | zero => exact absurd hab (Nat.not_succ_le_zero _)
      | succ b' =>
        have hab' : a' ≤ b' := Nat.le_of_succ_le_succ hab
        have tAB : T K l (a' + 1) (b' + 1) = K.add (K.mul (esym K l (a' + 2)) (esym K l (b' + 2))) (K.neg (K.mul (esym K l (a' + 1)) (esym K l (b' + 3)))) := rfl
        have tab : T K l a' b' = K.add (K.mul (esym K l (a' + 1)) (esym K l (b' + 1))) (K.neg (K.mul (esym K l a') (esym K l (b' + 2)))) := rfl
        have tAb : T K l (a' + 1) b' = K.add (K.mul (esym K l (a' + 2)) (esym K l (b' + 1))) (K.neg (K.mul (esym K l (a' + 1)) (esym K l (b' + 2)))) := rfl
        have taB : T K l a' (b' + 1) = K.add (K.mul (esym K l (a' + 1)) (esym K l (b' + 2))) (K.neg (K.mul (esym K l a') (esym K l (b' + 3)))) := rfl
        have mid : O.le K.zero (K.add (K.mul (esym K l (a' + 2)) (esym K l (b' + 1))) (K.neg (K.mul (esym K l a') (esym K l (b' + 3))))) := by
          have t2 := IH a' (b' + 1) (Nat.le_succ_of_le hab')
          rw [taB] at t2
          rcases Nat.lt_or_ge a' b' with hlt | hge
          · have t1 := IH (a' + 1) b' hlt
            rw [tAb] at t1
            exact congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ t1 t2)
          · have heq : a' = b' := Nat.le_antisymm hab' hge
            subst heq
            exact congr_le K O rfl (by lib_ring) t2
        have e : T K (x :: l) (a' + 1) (b' + 1) = K.add (T K l (a' + 1) (b' + 1))
            (K.add (K.mul x (K.add (K.mul (esym K l (a' + 2)) (esym K l (b' + 1))) (K.neg (K.mul (esym K l a') (esym K l (b' + 3))))))
              (K.mul (K.mul x x) (T K l a' b'))) := by
          show K.add (K.mul (K.add (esym K l (a' + 2)) (K.mul x (esym K l (a' + 1)))) (K.add (esym K l (b' + 2)) (K.mul x (esym K l (b' + 1)))))
            (K.neg (K.mul (K.add (esym K l (a' + 1)) (K.mul x (esym K l a'))) (K.add (esym K l (b' + 3)) (K.mul x (esym K l (b' + 2)))))) = _
          rw [tAB, tab]; lib_ring
        rw [e]
        exact nn_add K O (IH (a' + 1) (b' + 1) hab) (nn_add K O (O.mul_nonneg _ _ hx0 mid)
          (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx0 hx0) (IH a' b' hab')))

/-- **TP2**: e_a e_{b+2} ≤ e_{a+1} e_{b+1} for a ≤ b (nonnegative entries). -/
theorem tp2 (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (a b : Nat) (hab : a ≤ b) :
    O.le (K.mul (esym K l a) (esym K l (b + 2))) (K.mul (esym K l (a + 1)) (esym K l (b + 1))) :=
  le_of_diff K O (tp2_T K O l hx a b hab) (by unfold T; lib_ring)

/-- **Log-concavity of e_k** (nonnegative entries, any length). -/
theorem esym_lc (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (k : Nat) :
    O.le (K.mul (esym K l k) (esym K l (k + 2))) (K.mul (esym K l (k + 1)) (esym K l (k + 1))) :=
  tp2 K O l hx k k (Nat.le_refl k)

end LibEsymTP2

#print axioms LibEsymTP2.tp2_T
#print axioms LibEsymTP2.tp2
#print axioms LibEsymTP2.esym_lc

#print axioms LibEsymTP2.nn_add
#print axioms LibEsymTP2.le_of_diff
#print axioms LibEsymTP2.esym_nn

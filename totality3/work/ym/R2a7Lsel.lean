/-
  ym/R2a7Lsel — T45, G56e-4b5 [T1] (R2a-7h, step h5): choosing the block length L and the t-bin.
  With g(L) = 10⁴·L²·x:
      ratio   g(n+1)·n² = g(n)·(n+1)²
      step    5 ≤ n + 1, g(n) ≤ 900  ⇒  g(n+1) ≤ 1521        (1521·n² ≥ 900·(n+1)² for n ≥ 4)
      lsel    0 ≤ x, g(4) ≤ 1521, 900 ≤ g(B), 4 ≤ B  ⇒  ∃ L, 4 ≤ L ∧ L ≤ B ∧ 900 ≤ g(L) ∧ g(L) ≤ 1521
      tbin    900 ≤ s ≤ 1521  ⇒  ∃ i < 9, (30 + i)² ≤ s ≤ (31 + i)²
  (an induction on Nat with O.le_total; no decidability of the order is used).  Lean 4 core only, no axioms.
-/
import ym.R2a7FoldB

namespace R2a7Lsel

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def g (x : R) (L : Nat) : R := K.mul (cN K 10000) (K.mul (K.mul (cN K L) (cN K L)) x)

theorem ratio (x : R) (n : Nat) :
    K.mul (g K x (n + 1)) (K.mul (cN K n) (cN K n)) = K.mul (g K x n) (K.mul (cN K (n + 1)) (cN K (n + 1))) := by
  unfold g
  generalize cN K (n + 1) = A
  generalize cN K n = B
  lib_ring

theorem step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (d : Nat)
    (hg : O.le (g K x (d + 4)) (cN K 900)) : O.le (g K x (d + 5)) (cN K 1521) := by
  have hp : YMChain.Pos K O (K.mul (cN K (d + 4)) (cN K (d + 4))) :=
    B2Box.pos_mul K O _ _ (R2aPos.cpos K O h1 h10 (d + 3)) (R2aPos.cpos K O h1 h10 (d + 3))
  have q := O.mul_nonneg _ _ (BDom.cnn K O h1 9) (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
    (O.mul_nonneg _ _ (BDom.cnn K O h1 69) (O.mul_nonneg _ _ (BDom.cnn K O h1 d) (BDom.cnn K O h1 d)))
    (O.mul_nonneg _ _ (BDom.cnn K O h1 352) (BDom.cnn K O h1 d))) (BDom.cnn K O h1 204))
  have c : O.le (K.mul (cN K 900) (K.mul (cN K (d + 5)) (cN K (d + 5)))) (K.mul (cN K 1521) (K.mul (cN K (d + 4)) (cN K (d + 4)))) := by
    refine R2a7Fold.le_of_sub K O _ _ (O.le_trans _ _ _ q (N0Close.le_eq K O _ _ ?_))
    rw [SU2Char.cN_add K d 5, SU2Char.cN_add K d 4]
    generalize cN K d = D
    unfold SU2Char.cN
    ring_z
  have a := O.mul_le_mul_right _ _ _ hg (O.mul_nonneg _ _ (BDom.cnn K O h1 (d + 5)) (BDom.cnn K O h1 (d + 5)))
  have t := O.le_trans _ _ _ (N0Close.le_eq K O _ _ (ratio K x (d + 4))) (O.le_trans _ _ _ a c)
  have dd := BDom.subNN K O _ _ t
  have d2 : O.le K.zero (K.mul (K.mul (cN K (d + 4)) (cN K (d + 4))) (K.add (cN K 1521) (K.neg (g K x (d + 4 + 1))))) :=
    O.le_trans _ _ _ dd (N0Close.le_eq K O _ _ (by
      generalize g K x (d + 4 + 1) = G; generalize cN K (d + 4) = N; generalize cN K 1521 = C; lib_ring))
  exact R2a7Fold.le_of_sub K O _ _ (B2Box.nn_cancel K O _ _ hp d2)

theorem lsel_aux (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (h4 : O.le (g K x 4) (cN K 1521)) : ∀ d : Nat,
    (∃ L : Nat, 4 ≤ L ∧ L ≤ d + 4 ∧ O.le (cN K 900) (g K x L) ∧ O.le (g K x L) (cN K 1521) ∧ (L = 4 ∨ ∃ e : Nat, L = e + 5 ∧ O.le (g K x (e + 4)) (cN K 900))) ∨
      O.le (g K x (d + 4)) (cN K 900)
  | 0 => by
    cases O.le_total (cN K 900) (g K x 4) with
    | inl h => exact Or.inl ⟨4, Nat.le_refl 4, Nat.le_refl 4, h, h4, Or.inl rfl⟩
    | inr h => exact Or.inr h
  | d + 1 => by
    cases lsel_aux h1 h10 x h4 d with
    | inl h =>
      cases h with
      | intro L hL => exact Or.inl ⟨L, hL.1, Nat.le_succ_of_le hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
    | inr hle =>
      cases O.le_total (cN K 900) (g K x (d + 1 + 4)) with
      | inl h => exact Or.inl ⟨d + 1 + 4, Nat.le_add_left 4 (d + 1), Nat.le_refl _, h, step K O h1 h10 x d hle, Or.inr ⟨d, rfl, hle⟩⟩
      | inr h => exact Or.inr h

theorem lsel (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (h4 : O.le (g K x 4) (cN K 1521)) (d : Nat)
    (hB : O.le (cN K 900) (g K x (d + 4))) :
    ∃ L : Nat, 4 ≤ L ∧ L ≤ d + 4 ∧ O.le (cN K 900) (g K x L) ∧ O.le (g K x L) (cN K 1521) ∧ (L = 4 ∨ ∃ e : Nat, L = e + 5 ∧ O.le (g K x (e + 4)) (cN K 900)) := by
  cases lsel_aux K O h1 h10 x h4 d with
  | inl h => exact h
  | inr h =>
    -- g(d+4) ≤ 900 ≤ g(d+4): take L = d + 4 (then d = 0 gives L = 4, else the predecessor is ≤ 900)
    cases d with
    | zero => exact ⟨4, Nat.le_refl 4, Nat.le_refl 4, hB, O.le_trans _ _ _ h (SU2CharExp.cN_mono K O h1 900 1521 (by decide)), Or.inl rfl⟩
    | succ e =>
      cases lsel_aux K O h1 h10 x h4 e with
      | inl h' =>
        cases h' with
        | intro L hL => exact ⟨L, hL.1, Nat.le_succ_of_le hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2⟩
      | inr hle => exact ⟨e + 1 + 4, Nat.le_add_left 4 (e + 1), Nat.le_refl _, hB, step K O h1 h10 x e hle, Or.inr ⟨e, rfl, hle⟩⟩

/-- the t-bins [(30 + i)², (31 + i)²], i < 9 -/
theorem tbin (h1 : O.le K.zero K.one) (s : R) (hs0 : O.le (cN K 900) s) (hs1 : O.le s (cN K 1521)) :
    ∃ i : Nat, i < 9 ∧ O.le (cN K ((30 + i) * (30 + i))) s ∧ O.le s (cN K ((31 + i) * (31 + i))) := by
  cases O.le_total s (cN K 961) with
  | inl h0 => exact ⟨0, by decide, hs0, h0⟩
  | inr k0 =>
    cases O.le_total s (cN K 1024) with
    | inl h1 => exact ⟨1, by decide, k0, h1⟩
    | inr k1 =>
      cases O.le_total s (cN K 1089) with
      | inl h2 => exact ⟨2, by decide, k1, h2⟩
      | inr k2 =>
        cases O.le_total s (cN K 1156) with
        | inl h3 => exact ⟨3, by decide, k2, h3⟩
        | inr k3 =>
          cases O.le_total s (cN K 1225) with
          | inl h4 => exact ⟨4, by decide, k3, h4⟩
          | inr k4 =>
            cases O.le_total s (cN K 1296) with
            | inl h5 => exact ⟨5, by decide, k4, h5⟩
            | inr k5 =>
              cases O.le_total s (cN K 1369) with
              | inl h6 => exact ⟨6, by decide, k5, h6⟩
              | inr k6 =>
                cases O.le_total s (cN K 1444) with
                | inl h7 => exact ⟨7, by decide, k6, h7⟩
                | inr k7 =>
                  exact ⟨8, by decide, k7, hs1⟩

end R2a7Lsel

#print axioms R2a7Lsel.ratio
#print axioms R2a7Lsel.step
#print axioms R2a7Lsel.lsel_aux
#print axioms R2a7Lsel.lsel
#print axioms R2a7Lsel.tbin

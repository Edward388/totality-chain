/-
  ym/VOneCutB — T45, (the copy of VOneCut with the two recursions required only below M, for boxes of finite length) G78m 6f-A′-2c (the L = ∞ piece of heat-lr), the logic: three sequences t, s, f on 0 ≤ i ≤ M with
      a_i·t(i+1) = b_i·t(i) + s(i),      k_i·s(i+1) = k'_i·s(i) − q_i·f(i)        (a, b, k, k', q > 0)
  and f concave (f(i) + f(i+2) ≤ 2 f(i+1)).  Then s changes sign at most once, from ≥ 0 to ≤ 0, so t ≥ 0 is carried
  upward from t(0) ≥ 0 while s ≥ 0 and downward from t(M) ≥ 0 while s ≤ 0.
    neg_tail   f(u) ≥ 0, f(u+1) ≤ 0  ⇒  f ≤ 0 from u + 1 on
    back       f ≤ 0 on [u, M), s(M) ≤ 0  ⇒  s(u) ≤ 0
    cut        s ≥ 0 on [0, M], or s ≥ 0 on [0, l] and s ≤ 0 on (l, M]
    all_nn     **t(i) ≥ 0 for every i ≤ M**
  Lean 4 core only, no axioms.
-/
import ym.DiagAsmO
import ym.VHPart
import ym.VThetaLo
import ym.VQChunk

namespace VOneCutB

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem np_cancel (P y : R) (hP : YMChain.Pos K O P) (h : O.le (K.mul P y) K.zero) : O.le y K.zero :=
  DiagAsmO.neg_of K O P y hP.1 hP.2 h

theorem nn_of_np (x : R) (h : O.le x K.zero) : O.le K.zero (K.neg x) :=
  O.le_trans _ _ _ (VHPart.le_sub K O _ _ h) (R2aAbs.leq K O _ _ (by lib_ring))

theorem np_of_nn (x y : R) (h : O.le K.zero y) (e : K.neg y = x) : O.le x K.zero := by
  rw [← e]
  apply VThetaLo.le_of_sub_nn K O
  exact O.le_trans _ _ _ h (R2aAbs.leq K O _ _ (by lib_ring))

structure Seq (t s f a b k k' q : Nat → R) (M : Nat) : Prop where
  pa : ∀ i, YMChain.Pos K O (a i)
  pb : ∀ i, YMChain.Pos K O (b i)
  pk : ∀ i, YMChain.Pos K O (k i)
  pk' : ∀ i, YMChain.Pos K O (k' i)
  pq : ∀ i, YMChain.Pos K O (q i)
  et : ∀ i, i < M → K.mul (a i) (t (i + 1)) = K.add (K.mul (b i) (t i)) (s i)
  es : ∀ i, i < M → K.mul (k i) (s (i + 1)) = K.add (K.mul (k' i) (s i)) (K.neg (K.mul (q i) (f i)))
  cc : ∀ i, i + 1 < M → O.le (K.add (f i) (f (i + 2))) (K.add (f (i + 1)) (f (i + 1)))
  sM : O.le (s M) K.zero
  t0 : O.le K.zero (t 0)
  s0 : O.le K.zero (s 0)
  tM : O.le K.zero (t M)

variable {t s f a b k k' q : Nat → R} {M : Nat} (H : Seq K O t s f a b k k' q M)
include H

theorem neg_tail (u : Nat) (h0 : O.le K.zero (f u)) (h1 : O.le (f (u + 1)) K.zero) : ∀ d, u + 1 + d ≤ M →
    O.le (f (u + 1 + d)) K.zero ∧ O.le (f (u + 1 + d)) (f (u + d))
  | 0, _ => ⟨h1, O.le_trans _ _ _ h1 h0⟩
  | d + 1, hd => by
    have ih := neg_tail u h0 h1 d (Nat.le_trans (Nat.le_succ _) hd)
    have c := H.cc (u + d) (by show u + d + 1 + 1 ≤ M; rw [show u + d + 1 + 1 = u + 1 + (d + 1) by lib_nat]; exact hd)
    rw [show u + d + 2 = u + 1 + (d + 1) by lib_nat, show u + d + 1 = u + 1 + d by lib_nat] at c
    have le : O.le (f (u + 1 + (d + 1))) (f (u + 1 + d)) := by
      have m := O.add_le_add _ _ _ _ c ih.2
      apply VThetaLo.le_of_sub_nn K O
      refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ m) (R2aAbs.leq K O _ _ ?_)
      generalize f (u + 1 + (d + 1)) = x
      generalize f (u + 1 + d) = y
      generalize f (u + d) = z
      lib_ring
    exact ⟨O.le_trans _ _ _ le ih.1, by rw [show u + (d + 1) = u + 1 + d by lib_nat]; exact le⟩

theorem back : ∀ d u, u + d = M → (∀ i, u ≤ i → i < M → O.le (f i) K.zero) → O.le (s u) K.zero
  | 0, u, e, _ => by
    have e' : u = M := e
    rw [e']
    exact H.sM
  | d + 1, u, e, h => by
    have ih := back d (u + 1) (by rw [← e]; lib_nat) (fun i hi hM => h i (Nat.le_trans (Nat.le_succ _) hi) hM)
    have hu : u < M := by
      show u + 1 ≤ M
      rw [← e, show u + (d + 1) = u + 1 + d by lib_nat]
      exact Nat.le_add_right (u + 1) d
    have fu := nn_of_np K O _ (h u (Nat.le_refl u) hu)
    have x := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (H.pk u).1 (nn_of_np K O _ ih)) (O.mul_nonneg _ _ (H.pq u).1 fu)
    apply np_cancel K O (k' u) _ (H.pk' u)
    refine np_of_nn K O _ _ x ?_
    have es := H.es u hu
    have e1 : K.mul (k u) (K.neg (s (u + 1))) = K.neg (K.mul (k u) (s (u + 1))) := by
      generalize s (u + 1) = y
      generalize k u = z
      lib_ring
    rw [e1, es]
    generalize s u = y
    generalize k' u = z
    generalize q u = w
    generalize f u = v
    lib_ring

/-- after a nonnegative f and a nonpositive s, every later s is nonpositive -/
theorem stay (j : Nat) (hf : O.le K.zero (f j)) (hs : O.le (s (j + 1)) K.zero) : ∀ d, j + 1 + d ≤ M →
    O.le (s (j + 1 + d)) K.zero ∧ (O.le K.zero (f (j + d)) ∨ ∀ i, j + 1 + d ≤ i → i ≤ M → O.le (f i) K.zero)
  | 0, _ => ⟨hs, Or.inl hf⟩
  | d + 1, hd => by
    have ih := stay j hf hs d (Nat.le_trans (Nat.le_succ _) hd)
    have fin : (∀ i, j + 1 + d ≤ i → i ≤ M → O.le (f i) K.zero) →
        O.le (s (j + 1 + (d + 1))) K.zero ∧ (O.le K.zero (f (j + (d + 1))) ∨ ∀ i, j + 1 + (d + 1) ≤ i → i ≤ M → O.le (f i) K.zero) := fun h => by
      have ⟨r, hr⟩ := VQChunk.le_ex hd
      refine ⟨back K O H r _ hr.symm (fun i hi hM => h i (Nat.le_trans (Nat.le_succ _) hi) (Nat.le_of_lt hM)), Or.inr ?_⟩
      exact fun i hi hM => h i (Nat.le_trans (Nat.le_succ _) hi) hM
    cases O.le_total K.zero (f (j + 1 + d)) with
    | inl hp =>
      refine ⟨?_, Or.inl (by rw [show j + (d + 1) = j + 1 + d by lib_nat]; exact hp)⟩
      apply np_cancel K O (k (j + 1 + d)) _ (H.pk _)
      have x := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (H.pk' (j + 1 + d)).1 (nn_of_np K O _ ih.1)) (O.mul_nonneg _ _ (H.pq (j + 1 + d)).1 hp)
      refine np_of_nn K O _ _ x ?_
      have es := H.es (j + 1 + d) hd
      have e1 : s (j + 1 + (d + 1)) = s (j + 1 + d + 1) := rfl
      rw [e1, es]
      generalize s (j + 1 + d) = y
      generalize k' (j + 1 + d) = z
      generalize q (j + 1 + d) = w
      generalize f (j + 1 + d) = v
      lib_ring
    | inr hn =>
      cases ih.2 with
      | inr h => exact fin h
      | inl h =>
        refine fin (fun i hi hM => ?_)
        have ⟨r, hr⟩ := VQChunk.le_ex hi
        have nt := neg_tail K O H (j + d) h (by rw [show j + d + 1 = j + 1 + d by lib_nat]; exact hn) r
          (by rw [show j + d + 1 + r = j + 1 + d + r by lib_nat, ← hr]; exact hM)
        rw [show j + d + 1 + r = j + 1 + d + r by lib_nat, ← hr] at nt
        exact nt.1

theorem cut : ∀ i, i ≤ M → (∀ j, j ≤ i → O.le K.zero (s j)) ∨
    (∃ l, l < M ∧ (∀ j, j ≤ l → O.le K.zero (s j)) ∧ ∀ j, l + 1 ≤ j → j ≤ M → O.le (s j) K.zero)
  | 0, _ => Or.inl (fun j hj => by
      cases j with
      | zero => exact H.s0
      | succ j => exact absurd hj (Nat.not_succ_le_zero j))
  | i + 1, hi => by
    cases cut i (Nat.le_trans (Nat.le_succ _) hi) with
    | inr h => exact Or.inr h
    | inl h =>
      cases O.le_total K.zero (s (i + 1)) with
      | inl hp =>
        refine Or.inl (fun j hj => ?_)
        cases Nat.lt_or_ge j (i + 1) with
        | inl hl => exact h j (Nat.le_of_succ_le_succ hl)
        | inr hg => rw [Nat.le_antisymm hj hg]; exact hp
      | inr hn =>
        refine Or.inr ⟨i, hi, h, fun j hj hM => ?_⟩
        have hf : O.le K.zero (f i) := by
          apply B2Box.nn_cancel K O (q i) _ (H.pq i)
          have x := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (H.pk' i).1 (h i (Nat.le_refl i))) (O.mul_nonneg _ _ (H.pk i).1 (nn_of_np K O _ hn))
          refine O.le_trans _ _ _ x (R2aAbs.leq K O _ _ ?_)
          have es := H.es i hi
          have e1 : K.mul (k i) (K.neg (s (i + 1))) = K.neg (K.mul (k i) (s (i + 1))) := by
            generalize s (i + 1) = y
            generalize k i = z
            lib_ring
          rw [e1, es]
          generalize s i = y
          generalize k' i = z
          generalize q i = w
          generalize f i = v
          lib_ring
        have ⟨r, hr⟩ := VQChunk.le_ex hj
        have st := stay K O H i hf hn r (by rw [← hr]; exact hM)
        rw [← hr] at st
        exact st.1

theorem up (l : Nat) (h : ∀ j, j ≤ l → O.le K.zero (s j)) : ∀ j, j ≤ l + 1 → j ≤ M → O.le K.zero (t j)
  | 0, _, _ => H.t0
  | j + 1, hj, hjM => by
    have hl := Nat.le_of_succ_le_succ hj
    apply B2Box.nn_cancel K O (a j) _ (H.pa j)
    rw [H.et j hjM]
    exact HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (H.pb j).1 (up l h j (Nat.le_trans hl (Nat.le_succ l)) (Nat.le_trans (Nat.le_succ j) hjM))) (h j hl)

theorem down (l : Nat) (h : ∀ j, l + 1 ≤ j → j ≤ M → O.le (s j) K.zero) : ∀ d j, j + d = M → l + 1 ≤ j → O.le K.zero (t j)
  | 0, j, e, _ => by
    have e' : j = M := e
    rw [e']
    exact H.tM
  | d + 1, j, e, hj => by
    have ih := down l h d (j + 1) (by rw [← e]; lib_nat) (Nat.le_trans hj (Nat.le_succ j))
    have hjM : j ≤ M := by rw [← e]; exact Nat.le_add_right j _
    apply B2Box.nn_cancel K O (b j) _ (H.pb j)
    have x := HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (H.pa j).1 ih) (nn_of_np K O _ (h j hj hjM))
    have hjlt : j < M := by
      show j + 1 ≤ M
      rw [← e, show j + (d + 1) = j + 1 + d by lib_nat]
      exact Nat.le_add_right _ _
    rw [H.et j hjlt] at x
    refine O.le_trans _ _ _ x (R2aAbs.leq K O _ _ ?_)
    generalize K.mul (b j) (t j) = y
    generalize s j = z
    lib_ring

/-- **t ≥ 0 on the whole range** -/
theorem all_nn (i : Nat) (hi : i ≤ M) : O.le K.zero (t i) := by
  cases cut K O H M (Nat.le_refl M) with
  | inl h => exact up K O H M h i (Nat.le_trans hi (Nat.le_succ M)) hi
  | inr h =>
    obtain ⟨l, _, h1, h2⟩ := h
    cases Nat.lt_or_ge l i with
    | inl hl =>
      have ⟨d, hd⟩ := VQChunk.le_ex hi
      exact down K O H l h2 d i hd.symm hl
    | inr hg => exact up K O H l h1 i (Nat.le_trans hg (Nat.le_succ l)) hi

#print axioms VOneCutB.neg_tail
#print axioms VOneCutB.back
#print axioms VOneCutB.stay
#print axioms VOneCutB.cut
#print axioms VOneCutB.up
#print axioms VOneCutB.down
#print axioms VOneCutB.all_nn

end VOneCutB


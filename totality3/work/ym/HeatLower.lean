/-
  ym/HeatLower — T45, G44a1: for the heat list (0 ≤ Q ≤ 1), H_{j+1} ≤ 2Q⁶ H_j, hence c₁ ≤ 4Q⁶ c₀ for every
  truncation, and any q ≥ 0 with 2c₀q³ ≤ c₁ satisfies q³ ≤ 2Q⁶. Lean 4 core only, no axioms.
-/
import ym.SecondRingChain
import ym.SecondRingShift

namespace HeatLower

open YMChain LinkIntegral SU2Char QBinom SecondRingC1

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- H_{j+1} ≤ 2Q⁶ H_j -/
theorem hH_ratio6 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (j : Nat) :
    O.le (hH K Q (j + 1)) (K.mul (K.mul (cN K 2) (pwR K Q 6)) (hH K Q j)) := by
  unfold hH
  have eE : (j + 1) * (j + 1 + 2) + (j + 1) * (j + 1 + 2) = (j * (j + 2) + j * (j + 2)) + (6 + 4 * j) := by lib_nat
  rw [eE, GKS.pwR_add, show j + 1 + 1 = j + 2 from rfl]
  generalize hP : pwR K Q (j * (j + 2) + j * (j + 2)) = P
  have hP0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O Q hQ0 h1 _
  have hr := SmallQ.pw_anti K O h1 Q hQ0 hQ1 6 (4 * j)
  have m := SU2CharExp.cN_mono K O h1 (j + 2) (2 * (j + 1)) (by
    show j + 2 ≤ 2 * (j + 1)
    rw [show 2 * (j + 1) = (j + 2) + j by lib_nat]; exact Nat.le_add_right _ _)
  rw [SU2CharExp.cN_mul] at m
  have s1 := O.mul_le_mul_right _ _ (K.mul (cN K (j + 2)) P) hr (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hP0)
  have s2 := O.mul_le_mul_right _ _ (K.mul P (pwR K Q 6)) m (O.mul_nonneg _ _ hP0 (AreaLower.pw_nn K O Q hQ0 h1 6))
  rw [show K.mul (pwR K Q (6 + 4 * j)) (K.mul (cN K (j + 2)) P) = K.mul (cN K (j + 2)) (K.mul P (pwR K Q (6 + 4 * j))) by lib_ring,
    show K.mul (pwR K Q 6) (K.mul (cN K (j + 2)) P) = K.mul (cN K (j + 2)) (K.mul P (pwR K Q 6)) by lib_ring] at s1
  rw [show K.mul (K.mul (cN K 2) (cN K (j + 1))) (K.mul P (pwR K Q 6))
      = K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (cN K (j + 1)) P) by lib_ring] at s2
  exact O.le_trans _ _ _ s1 s2

/-- c₁ ≤ 4Q⁶ c₀ for every truncation -/
theorem c1_le4 (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (L : Nat) :
    O.le (C K (hH K Q) L 1) (K.mul (K.mul (cN K 4) (pwR K Q 6)) (C K (hH K Q) L 0)) := by
  have hHn := hH_nn K O h1 Q hQ0
  have hs : O.le (sumN K (fun j => K.mul (hH K Q j) (hH K Q (j + 1))) L)
      (K.mul (K.mul (cN K 2) (pwR K Q 6)) (C K (hH K Q) L 0)) := by
    rw [c0_eq, ← sumN_mul]
    apply sumN_mono K O; intro j
    have := O.mul_le_mul_right _ _ (hH K Q j) (hH_ratio6 K O h1 Q hQ0 hQ1 j) (hHn j)
    rw [K.mul_comm (hH K Q (j + 1)), show K.mul (K.mul (K.mul (cN K 2) (pwR K Q 6)) (hH K Q j)) (hH K Q j)
      = K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (hH K Q j) (hH K Q j)) by lib_ring] at this
    exact this
  refine O.le_trans _ _ _ (c1_le K O h1 (hH K Q) hHn L) ?_
  have := O.add_le_add _ _ _ _ hs hs
  rw [show K.add (K.mul (K.mul (cN K 2) (pwR K Q 6)) (C K (hH K Q) L 0)) (K.mul (K.mul (cN K 2) (pwR K Q 6)) (C K (hH K Q) L 0))
    = K.mul (K.mul (cN K 4) (pwR K Q 6)) (C K (hH K Q) L 0) by unfold cN; lib_ring] at this
  exact this

/-- **G44a1**: 2c₀q³ ≤ c₁ ⇒ q³ ≤ 2Q⁶ (L ≥ 1) -/
theorem q_bound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (q : R) (L : Nat) (hq : O.le (K.mul (K.mul (cN K 2) (C K (hH K Q) (L + 1) 0)) (pwR K q 3)) (C K (hH K Q) (L + 1) 1)) :
    O.le (pwR K q 3) (K.mul (cN K 2) (pwR K Q 6)) := by
  have c0p := SecondRingHeat.c0_ge K O h1 Q hQ0 L
  have c00 : O.le K.zero (C K (hH K Q) (L + 1) 0) := O.le_trans _ _ _ h1 c0p
  have c0ne : C K (hH K Q) (L + 1) 0 ≠ K.zero := fun e => by rw [e] at c0p; exact h10 (O.le_antisymm _ _ c0p h1)
  have t := O.le_trans _ _ _ hq (c1_le4 K O h1 Q hQ0 hQ1 (L + 1))
  rw [show K.mul (K.mul (cN K 2) (C K (hH K Q) (L + 1) 0)) (pwR K q 3)
      = K.mul (pwR K q 3) (K.mul (cN K 2) (C K (hH K Q) (L + 1) 0)) by lib_ring,
    show K.mul (K.mul (cN K 4) (pwR K Q 6)) (C K (hH K Q) (L + 1) 0)
      = K.mul (K.mul (cN K 2) (pwR K Q 6)) (K.mul (cN K 2) (C K (hH K Q) (L + 1) 0)) by unfold cN; lib_ring] at t
  exact O.pos_cancel _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) c00)
    (SecondRingAlg.mul_ne K O _ _ (SU2CharExp.cN_nn K O h1 2) (GridQ.cN_pos K O h1 h10 1) c0ne) t

/-- cg(a, b, a+b) = 1 -/
theorem cg_top1 : ∀ a b, Fusion.cg a b (a + b) = 1
  | 0, b => by show SU2Haar.dl b (0 + b) = 1; rw [Nat.zero_add]; exact SU2Char.dl_self b
  | a + 1, 0 => SU2Char.dl_self (a + 1)
  | a + 1, b + 1 => by
    show Fusion.cg a b (a + 1 + (b + 1)) + SU2Haar.dl (b + a + 2) (a + 1 + (b + 1)) = 1
    rw [show a + 1 + (b + 1) = b + a + 2 by lib_nat, Fusion.cg_top a b (b + a + 2) (by
      rw [show b + a + 2 = (a + b) + 2 by lib_nat]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_succ _)),
      SU2Char.dl_self]

theorem term_le (f : Nat → R) (hf : ∀ j, O.le K.zero (f j)) : ∀ L j, j < L → O.le (f j) (sumN K f L)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, j, h => by
    cases Nat.lt_or_ge j L with
    | inl h' => exact O.le_trans _ _ _ (term_le f hf L j h') (sumN_succ_ge K O f hf L)
    | inr h' =>
      have e : j = L := Nat.le_antisymm (Nat.le_of_lt_succ h) h'
      subst e
      have := O.add_le_add _ _ _ _ (sumN_nn K O f hf j) (O.le_refl (f j))
      rw [show K.add K.zero (f j) = f j by lib_ring] at this; exact this

/-- **G44a2**: C_{a+b}(L) ≥ H_a H_b for a, b < L (any nonnegative list) -/
theorem C_ge_term (h1 : O.le K.zero K.one) (H : Nat → R) (hH : ∀ j, O.le K.zero (H j)) (L a b : Nat)
    (ha : a < L) (hb : b < L) : O.le (K.mul (H a) (H b)) (C K H L (a + b)) := by
  have tn := SecondRingShift.T_nn K O h1 H hH (a + b)
  have i1 := term_le K O _ (tn a) L b hb
  have i2 := term_le K O (fun j => sumN K (fun k => SecondRingShift.T K H (a + b) j k) L)
    (fun j => sumN_nn K O _ (tn j) L) L a ha
  have := O.le_trans _ _ _ i1 i2
  rw [show SecondRingShift.T K H (a + b) a b = K.mul (H a) (H b) by
    unfold SecondRingShift.T; rw [cg_top1]; unfold cN; lib_ring] at this
  exact this

end HeatLower

#print axioms HeatLower.hH_ratio6
#print axioms HeatLower.c1_le4
#print axioms HeatLower.q_bound
#print axioms HeatLower.cg_top1
#print axioms HeatLower.term_le
#print axioms HeatLower.C_ge_term

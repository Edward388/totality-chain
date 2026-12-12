/-
  ym/HeatLR8G — T45, G60 raised to Q ≤ 0.8 at every truncation: heat-lr holds for every n once 5Q ≤ 4
  (n = 0 by HeatN0Box with 5(1 − Q) ≥ 1, n ≥ 1 by HeatLRMidC), so
    one_le5        5Q ≤ 4 ⇒ 1 ≤ 5(1 − Q)
    lr_upper8      LRat (C(hH Q, L)) K_Q n for every n, L    (0 < Q, 5Q ≤ 4)
    q4m            5Q ≤ 4 ⇒ 2 (Q²)² ≤ 1    (625Q⁴ ≤ 256)
    first_step8    HeatFirstStep.first_step for 0 < Q, 5Q ≤ 4 (HeatLR7G.first_step7 had 10Q ≤ 7)
  Lean 4 core only, no axioms.
-/
import ym.HeatLRAll
import ym.HeatLR7G
import ym.PairNMidE

namespace HeatLR8G

open YMChain LinkIntegral SU2Char HeatPair HeatR MigdalCone SecondRingC1 HeatLR7

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem one_le5 (h1 : O.le K.zero K.one) (Q : R) (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) :
    O.le K.one (K.mul (cN K 5) (K.add K.one (K.neg Q))) := by
  have a := AltSum.le_sub K O _ _ h4
  have b := O.add_le_add _ _ _ _ (O.le_refl K.one) a
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_))
  · lib_ring
  · rw [show cN K 5 = K.add K.one (cN K 4) from rfl]
    generalize cN K 4 = c; lib_ring

theorem lr_upper8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) (L n : Nat) :
    DecLR.LRat K O (C K (hH K Q) L) (HeatLRUpperK.kQ K Q) n := by
  have hQ1 : O.le Q K.one := (PairNMid.mid_facts K O h1 h10 Q hQ0 h4).1
  cases n with
  | zero =>
    exact HeatLRAll.lr_upper_all3 K O h1 h10 Q hQ0 hQ1 hQne 0 L
      (Or.inr (Or.inr (Or.inr ⟨rfl, 5, one_le5 K O h1 Q h4⟩)))
  | succ n =>
    exact HeatLRAll.lr_upper_all3 K O h1 h10 Q hQ0 hQ1 hQne (n + 1) L
      (Or.inr (Or.inl ⟨h4, Nat.succ_le_succ (Nat.zero_le n)⟩))

/-- 5Q ≤ 4 ⇒ 2 (Q²)² ≤ 1 -/
theorem q4m (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (h4 : O.le (K.mul (cN K 5) Q) (cN K 4)) : O.le (K.mul (cN K 2) (pwR K (pwR K Q 2) 2)) K.one := by
  have e : pwR K (pwR K Q 2) 2 = pwR K Q 4 := by
    show K.mul (K.mul K.one (K.mul (K.mul K.one Q) Q)) (K.mul (K.mul K.one Q) Q)
      = K.mul (K.mul (K.mul (K.mul K.one Q) Q) Q) Q
    lib_ring
  rw [e]
  have y0 : O.le K.zero (K.mul (cN K 5) Q) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 5) hQ0
  have pm := SU2Strong4D.pw_mono K O h1 _ _ y0 h4 4
  rw [GKS2.pwR_mul K, PairNMidE.pw_cN K, PairNMidE.pw_cN K, show (5 ^ 4 : Nat) = 625 from rfl,
    show (4 ^ 4 : Nat) = 256 from rfl] at pm
  have c625 := N0CellD.one_le_cN K O h1 625 (by decide)
  apply O.pos_cancel _ _ (cN K 625) (O.le_trans _ _ _ h1 c625) (N0CellD.ne_of_one_le K O h1 h10 _ c625)
  have b := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 2) pm
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b
    (O.le_trans _ _ _ (N0Close.le_eq K O _ _ (SU2CharExp.cN_mul K 2 256).symm)
      (O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 (2 * 256) 625 (by decide)) (N0Close.le_eq K O _ _ (K.one_mul _).symm))))
  generalize cN K 2 = a; generalize cN K 625 = b; generalize pwR K Q 4 = p; lib_ring

/-- **G60 (a) at Q ≤ 0.8**: one product of a weight below K_{Q²} lies below K_Q, at every level -/
theorem first_step8 (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (h4 : O.le (K.mul (cN K 5) Q) (cN K 4))
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K Q 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K Xl Xl) (HeatLRUpperK.kQ K Q) n := by
  have ⟨xb, _, _, _⟩ := hXg
  have hQ1 : O.le Q K.one := (PairNMid.mid_facts K O h1 h10 Q hQ0 h4).1
  have q0 := AreaLower.pw_nn K O Q hQ0 h1 2
  have q1 : O.le (pwR K Q 2) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 2
  have qne := HeatGood.pw_ne K O h1 Q hQ0 hQne h10 2
  have hq2 := q4m K O h1 h10 Q hQ0 h4
  have Cnn := fun t => SecondRingA1.C_nn K O h1 (SecondRingC1.hH K Q) (SecondRingC1.hH_nn K O h1 Q hQ0) (M + 2) t
  have xxn := fun t => HeatL1All.cgc_nn K O Xl Xl (M + 1) hX xb xb t
  cases Nat.lt_or_ge (n + 1) (2 * M + 3) with
  | inl h =>
    have h1' := HeatL1All.heat_first K O F h1 h10 (pwR K Q 2) q0 q1 qne hq2 Xl hXg M hX g hg hg0 hxy n
    rw [HeatFirstStep.heat_C, HeatFirstStep.heat_C] at h1'
    exact HeatFirstStep.lr_at K O (cgc K Xl Xl) (SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2)) (HeatLRUpperK.kQ K Q) n
      (Cnn n) (Cnn (n + 1))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M n (Nat.le_of_succ_le (Nat.le_of_lt_succ h)))
      (HeatFirstStep.C_ne K O h1 h10 Q hQ0 hQne M (n + 1) (Nat.le_of_lt_succ h))
      (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 n) h1'
      (lr_upper8 K O h1 h10 Q hQ0 hQne h4 (M + 2) n)
  | inr h =>
    unfold DecLR.LRat
    rw [L1Full.cgc_far K Xl M hX (n + 1) h, show K.mul K.zero (HeatLRUpperK.kQ K Q n) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 (n + 1))

end HeatLR8G

#print axioms HeatLR8G.one_le5
#print axioms HeatLR8G.lr_upper8
#print axioms HeatLR8G.q4m
#print axioms HeatLR8G.first_step8

/-
  ym/HeatFirstStep — T45, G60 piece (a2): one bond-moving product of a weight below a heat list.
  If X is v-good of length M+2 and X = K_{Q²}·g (g nonincreasing, K_{Q²} the truncated heat list with q = Q²),
  then for 0 < Q, 2Q ≤ 1 and every n,
    X·X ≼_LR K_Q   (LRat (cgc X X) K_Q n,  K_Q(n) = (n+1) Q^{n(n+2)}).
  Chain: X·X ≼ K_{Q²}·K_{Q²} (HeatL1All.heat_first), the list product equals the heat product C(hH Q) (heat_C),
  C(hH Q) ≼ K_Q (HeatLRUpperK.lr_upper), joined by a local transitivity through the positive middle C.
  Lean 4 core only, no axioms.
-/
import ym.HeatL1All
import ym.HeatLRUpperK

namespace HeatFirstStep

open YMChain LinkIntegral SU2Char QBinom HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- local transitivity of the LR order through a middle sequence positive at n and n+1 -/
theorem lr_at (a b c : Nat → R) (n : Nat) (hb0 : O.le K.zero (b n)) (hb1 : O.le K.zero (b (n + 1)))
    (hbn0 : b n ≠ K.zero) (hbn1 : b (n + 1) ≠ K.zero) (ha : O.le K.zero (a n)) (hc : O.le K.zero (c n))
    (h1 : DecLR.LRat K O a b n) (h2 : DecLR.LRat K O b c n) : DecLR.LRat K O a c n := by
  unfold DecLR.LRat at *
  apply O.pos_cancel _ _ (K.mul (b n) (b (n + 1))) (O.mul_nonneg _ _ hb0 hb1)
    (fun e => hbn1 (O.pos_mul_eq_zero _ _ hb0 hbn0 e))
  have s1 := O.mul_le_mul_right _ _ _ h1 (O.mul_nonneg _ _ hb1 hc)
  have s2 := O.mul_le_mul_right _ _ _ h2 (O.mul_nonneg _ _ ha hb1)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

theorem C_ext (H H' : Nat → R) (L n : Nat) (h : ∀ j, j < L → H j = H' j) :
    SecondRingC1.C K H L n = SecondRingC1.C K H' L n := by
  unfold SecondRingC1.C
  apply SecondRing.sumN_ext_lt K _ _ L; intro j hj
  apply SecondRing.sumN_ext_lt K _ _ L; intro k hk
  rw [h j hj, h k hk]

/-- the list product of the heat list with q = Q² is the heat product C(hH Q) -/
theorem heat_C (Q : R) (L n : Nat) :
    cgc K (HeatDec.heat K (pwR K Q 2) 0 L) (HeatDec.heat K (pwR K Q 2) 0 L) n = SecondRingC1.C K (SecondRingC1.hH K Q) L n := by
  rw [SecondRingStep.cgc_eq, SecondRing.len_heat]
  apply C_ext; intro j hj
  rw [HeatGood.coY K (pwR K Q 2) L j hj]
  unfold HalfRatio.Yh SecondRingC1.hH
  rw [Migdal.pw_pw, show 2 * (j * (j + 2)) = j * (j + 2) + j * (j + 2) by lib_nat]

/-- positivity of the heat product inside its support -/
theorem C_ne (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q) (hQne : Q ≠ K.zero)
    (M n : Nat) (hn : n ≤ 2 * M + 2) : SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2) n ≠ K.zero := by
  have hHn := SecondRingC1.hH_nn K O h1 Q hQ0
  have Hne : ∀ j, SecondRingC1.hH K Q j ≠ K.zero := fun j e => by
    unfold SecondRingC1.hH at e
    exact HeatGood.pw_ne K O h1 Q hQ0 hQne h10 _ (O.pos_mul_eq_zero _ _ (SU2CharExp.cN_nn K O h1 _) (GridQ.cN_pos K O h1 h10 j) e)
  have key : ∀ a b, a < M + 2 → b < M + 2 → a + b = n → SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2) n ≠ K.zero := by
    intro a b ha hb hab
    have t := HeatLower.C_ge_term K O h1 (SecondRingC1.hH K Q) hHn (M + 2) a b ha hb
    rw [hab] at t
    exact L1Full.ne_of_ge K O _ _ (O.mul_nonneg _ _ (hHn a) (hHn b)) t
      (fun e => Hne b (O.pos_mul_eq_zero _ _ (hHn a) (Hne a) e))
  cases Nat.lt_or_ge n (M + 2) with
  | inl h => exact key n 0 h (Nat.zero_lt_succ _) (Nat.add_zero n)
  | inr h =>
    obtain ⟨e, he⟩ := HeatAssemble.ex_add (M + 1) n (Nat.le_of_succ_le h)
    have heM : e < M + 2 := by
      have t : M + 1 + e < M + 1 + (M + 2) := by
        rw [← he, show M + 1 + (M + 2) = 2 * M + 3 by lib_nat]; exact Nat.lt_succ_of_le hn
      exact Nat.lt_of_add_lt_add_left t
    exact key (M + 1) e (Nat.lt_succ_self _) heM he.symm

/-- **G60 (a)**: one product of a weight below K_{Q²} lies below K_Q, at every level -/
theorem first_step (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ0 : O.le K.zero Q)
    (hQne : Q ≠ K.zero) (h2Q : O.le (K.mul (cN K 2) Q) K.one)
    (Xl : List R) (hXg : L1Full.Good K O Xl) (M : Nat) (hX : Xl.length = M + 2)
    (g : Nat → R) (hg : ∀ m, O.le (g (m + 1)) (g m)) (hg0 : ∀ m, O.le K.zero (g m))
    (hxy : ∀ k, co K Xl k = K.mul (co K (HeatDec.heat K (pwR K Q 2) 0 (M + 2)) k) (g k)) (n : Nat) :
    DecLR.LRat K O (cgc K Xl Xl) (HeatLRUpperK.kQ K Q) n := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have ⟨xb, _, _, _⟩ := hXg
  -- conditions on q = Q²
  have hQ1 : O.le Q K.one := by
    have a := O.mul_le_mul_right _ _ Q (SU2CharExp.cN_mono K O h1 1 2 (by decide)) hQ0
    rw [show K.mul (cN K 1) Q = Q by unfold cN; lib_ring] at a
    exact O.le_trans _ _ _ a h2Q
  have q0 := AreaLower.pw_nn K O Q hQ0 h1 2
  have q1 : O.le (pwR K Q 2) K.one := Tail.pw_le_one K O h1 Q hQ0 hQ1 2
  have qne := HeatGood.pw_ne K O h1 Q hQ0 hQne h10 2
  have s2 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 2) hQ0) h2Q
  rw [show K.mul (K.mul (cN K 2) Q) (K.mul (cN K 2) Q) = K.mul (cN K 4) (pwR K Q 2) by
    show _ = K.mul (cN K 4) (K.mul (K.mul K.one Q) Q); unfold cN; lib_ring, K.one_mul] at s2
  have s4 := SecondRingAlg.sq_mono K O _ _ (O.mul_nonneg _ _ (nn 4) q0) s2
  rw [show K.mul (K.mul (cN K 4) (pwR K Q 2)) (K.mul (cN K 4) (pwR K Q 2)) = K.mul (cN K 16) (pwR K (pwR K Q 2) 2) by
    show _ = K.mul (cN K 16) (K.mul (K.mul K.one (pwR K Q 2)) (pwR K Q 2)); unfold cN; lib_ring, K.one_mul] at s4
  have hq2 : O.le (K.mul (cN K 2) (pwR K (pwR K Q 2) 2)) K.one :=
    O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 2 16 (by decide))
      (AreaLower.pw_nn K O _ q0 h1 2)) s4
  have Cnn := fun t => SecondRingA1.C_nn K O h1 (SecondRingC1.hH K Q) (SecondRingC1.hH_nn K O h1 Q hQ0) (M + 2) t
  have xxn := fun t => HeatL1All.cgc_nn K O Xl Xl (M + 1) hX xb xb t
  cases Nat.lt_or_ge (n + 1) (2 * M + 3) with
  | inl h =>
    have h1' := HeatL1All.heat_first K O F h1 h10 (pwR K Q 2) q0 q1 qne hq2 Xl hXg M hX g hg hg0 hxy n
    rw [heat_C, heat_C] at h1'
    exact lr_at K O (cgc K Xl Xl) (SecondRingC1.C K (SecondRingC1.hH K Q) (M + 2)) (HeatLRUpperK.kQ K Q) n
      (Cnn n) (Cnn (n + 1))
      (C_ne K O h1 h10 Q hQ0 hQne M n (Nat.le_of_succ_le (Nat.le_of_lt_succ h)))
      (C_ne K O h1 h10 Q hQ0 hQne M (n + 1) (Nat.le_of_lt_succ h))
      (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 n) h1'
      (HeatLRUpperK.lr_upper K O Q h1 h10 hQ0 h2Q (M + 2) n)
  | inr h =>
    unfold DecLR.LRat
    rw [L1Full.cgc_far K Xl M hX (n + 1) h, show K.mul K.zero (HeatLRUpperK.kQ K Q n) = K.zero by lib_ring]
    exact O.mul_nonneg _ _ (xxn n) (HeatLRUpperK.kQ_nn K O Q h1 hQ0 (n + 1))

end HeatFirstStep

#print axioms HeatFirstStep.lr_at
#print axioms HeatFirstStep.C_ext
#print axioms HeatFirstStep.heat_C
#print axioms HeatFirstStep.C_ne
#print axioms HeatFirstStep.first_step

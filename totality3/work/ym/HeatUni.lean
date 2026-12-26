/-
  ym/HeatUni — T45, MK-dec step M8 (b): the strict row of the squared heat list, uniformly in Q.
    wgt_mono    the weights grow with Q;  cc_lowU  a lower bound of c(n), uniform in q0 ≤ Q and in the length
    low_all     one such bound for all n ≤ N
    row_low', row_mid'   the rows with the factor 1 − ε, below and above the crossover
    row_uni     **for P0 < 1 there are ε > 0 and J with
                (n+1) h(n+1) ≤ (n+2) Q^{2n+3} (1 − ε) h(n)   for all 19/20 ≤ Q ≤ P0, all lengths M ≥ J and all n**
  (h = the coefficients hc of the squared heat list.)
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.VThUni
import ym.HeatLowPf

namespace HeatUni

open YMChain LinkIntegral SU2Char HeatR HeatPair MigdalCone CgSplit VLrRec VBoxRec VGgCore VLrBaseB HeatMargin HeatHalfJoin MKSplit HeatLowPf

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- one row with the factor 1 − ε -/
def RowE (Q ε : R) (M n : Nat) : Prop :=
  O.le (K.mul (cN K (n + 1)) (hc K Q M (n + 1)))
    (K.mul (cN K (n + 2)) (K.mul (K.mul (pwR K Q (2 * n + 3)) (K.add K.one (K.neg ε))) (hc K Q M n)))

variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)

include h1 in
theorem wgt_mono (q0 Q : R) (hq : O.le K.zero q0) (h : O.le q0 Q) (M d : Nat) (hd : d ≤ M) : O.le (wgt K q0 M d) (wgt K Q M d) :=
  N0CellC.mul_le_l K O _ _ _ (UVRec.to_sub K O _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.mul_le_mul hd hd))) (VTh3Lo.mono K O h1 q0 Q hq h _)

include h1 h10 in
theorem cc_lowU (q0 : R) (hQ : YMChain.Pos K O q0) (n : Nat) : ∃ e, YMChain.Pos K O e ∧ ∀ Q, O.le q0 Q → ∀ L, n + 1 ≤ L → O.le e (cc K Q L n) := by
  have p4 := B2Box.pos_succ K O h1 h10 3
  have one4 : ∀ x : R, O.le K.zero x → O.le x (VBoxRec.four K x) := fun x hx =>
    lby K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) hx) (by unfold VBoxRec.four cN; ring_z)
  cases halves n with
  | inl hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    refine ⟨wgt K q0 (2 * p + 2 + 2 * 0) (2 * 0), ?_, fun Q hqQ L hL => ?_⟩
    · have a := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 ((2 * p + 1) * (2 * p + 2) + (2 * p + 1)))
        (VLrSeq.pos_pwR K O h1 h10 q0 hQ ((2 * p + 2) * (2 * p + 2) + 0 * 0))
      have e : wgt K q0 (2 * p + 2 + 2 * 0) (2 * 0) = K.mul (cN K ((2 * p + 1) * (2 * p + 2) + (2 * p + 1) + 1)) (pwR K q0 ((2 * p + 2) * (2 * p + 2) + 0 * 0)) := by
        show K.mul (K.add (cN K ((2 * p + 2) * (2 * p + 2))) (K.neg K.zero)) (pwR K q0 ((2 * p + 2) * (2 * p + 2) + 0 * 0)) = _
        rw [show (2 * p + 2) * (2 * p + 2) = (2 * p + 1) * (2 * p + 2) + (2 * p + 1) + 1 by lib_nat]
        lib_ring
      rw [e]
      exact a
    · have hQn := O.le_trans _ _ _ hQ.1 hqQ
      obtain ⟨t, ht⟩ := LibNatSub.le_ex hL
      have hd : L - (p + 0) = (p + t) + 1 := by
        rw [ht, show 2 * p + 1 + t = (p + t + 1) + (p + 0) by lib_nat]
        exact LibNatSub.add_sub_r _ _
      have nn : ∀ c, c < p + 1 → O.le K.zero (HeatCg.mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) := fun c hc =>
        VBoxRec.mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => wgt_nn K O h1 Q hQn _ _
          (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc)) (by
            rw [show 2 * p + 2 + 2 * t = 2 * p + (2 + 2 * t) by lib_nat]
            exact Nat.le_add_right _ _)))) _
      have a := first_le K O (fun c => HeatCg.mulS K (2 * c) (QBinom.sumN K (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * c)) (L - (p + c)))) p nn
      have b := first_le K O (fun t => wgt K Q (2 * p + 2 + 2 * t) (2 * 0)) (p + t) (fun t _ => wgt_nn K O h1 Q hQn _ _ (Nat.zero_le _))
      rw [← hd] at b
      rw [cc_even]
      have n0 := HeatLRPair.sumN_nn_lt K O _ (p + 1) nn
      exact O.le_trans _ _ _ (wgt_mono K O h1 q0 Q hQ.1 hqQ _ _ (Nat.zero_le _)) (O.le_trans _ _ _ b (O.le_trans _ _ _ a (one4 _ n0)))
  | inr hn =>
    obtain ⟨p, hp⟩ := hn
    subst hp
    refine ⟨wgt K q0 (2 * p + 3 + 2 * 0) (2 * 0 + 1), ?_, fun Q hqQ L hL => ?_⟩
    · have a := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (4 * (p * p) + 12 * p + 7))
        (VLrSeq.pos_pwR K O h1 h10 q0 hQ ((2 * p + 3) * (2 * p + 3) + 1 * 1))
      have e : wgt K q0 (2 * p + 3 + 2 * 0) (2 * 0 + 1) = K.mul (cN K (4 * (p * p) + 12 * p + 7 + 1)) (pwR K q0 ((2 * p + 3) * (2 * p + 3) + 1 * 1)) := by
        show K.mul (K.add (cN K ((2 * p + 3) * (2 * p + 3))) (K.neg (cN K 1))) (pwR K q0 ((2 * p + 3) * (2 * p + 3) + 1 * 1)) = _
        rw [show cN K ((2 * p + 3) * (2 * p + 3)) = K.add (cN K (4 * (p * p) + 12 * p + 7 + 1)) (cN K 1) by
          rw [← SU2Char.cN_add K, show (2 * p + 3) * (2 * p + 3) = 4 * (p * p) + 12 * p + 7 + 1 + 1 by lib_nat]]
        generalize cN K (4 * (p * p) + 12 * p + 7 + 1) = u
        generalize cN K 1 = v
        lib_ring
      rw [e]
      exact a
    · have hQn := O.le_trans _ _ _ hQ.1 hqQ
      obtain ⟨t, ht⟩ := LibNatSub.le_ex hL
      have hd : L - (p + 0 + 1) = (p + t) + 1 := by
        rw [ht, show 2 * p + 1 + 1 + t = (p + t + 1) + (p + 0 + 1) by lib_nat]
        exact LibNatSub.add_sub_r _ _
      have nn : ∀ c, c < p + 1 → O.le K.zero (HeatCg.mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) := fun c hc =>
        VBoxRec.mulS_nn K O _ (HeatLRPair.sumN_nn_lt K O _ _ (fun t _ => wgt_nn K O h1 Q hQn _ _
          (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_refl 2) (Nat.le_of_lt_succ hc))) (by
            rw [show 2 * p + 3 + 2 * t = 2 * p + 1 + (2 + 2 * t) by lib_nat]
            exact Nat.le_add_right _ _)))) _
      have a := first_le K O (fun c => HeatCg.mulS K (2 * c + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * c + 1)) (L - (p + c + 1)))) p nn
      have wn : ∀ t, O.le K.zero (wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) := fun t => wgt_nn K O h1 Q hQn _ _ (by
        rw [show 2 * p + 3 + 2 * t = 2 * 0 + 1 + (2 * p + 2 + 2 * t) by lib_nat]
        exact Nat.le_add_right _ _)
      have b := first_le K O (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (p + t) (fun t _ => wn t)
      rw [← hd] at b
      have s0 := HeatLRPair.sumN_nn_lt K O (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)) (fun t _ => wn t)
      have dbl : O.le (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))
          (HeatCg.mulS K (2 * 0 + 1) (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))) := by
        refine lby K O _ _ _ s0 ?_
        show _ = K.add (K.add (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))
          (QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)))) (K.neg _)
        generalize QBinom.sumN K (fun t => wgt K Q (2 * p + 3 + 2 * t) (2 * 0 + 1)) (L - (p + 0 + 1)) = x
        lib_ring
      rw [cc_odd]
      have n0 := HeatLRPair.sumN_nn_lt K O _ (p + 1) nn
      exact O.le_trans _ _ _ (wgt_mono K O h1 q0 Q hQ.1 hqQ _ _ (Nat.succ_le_succ (Nat.zero_le _))) (O.le_trans _ _ _ b (O.le_trans _ _ _ dbl (O.le_trans _ _ _ a (one4 _ n0))))

include h1 h10 in
theorem low_all (q0 : R) (hq : YMChain.Pos K O q0) : ∀ N, ∃ e, YMChain.Pos K O e ∧ ∀ n, n ≤ N → ∀ Q, O.le q0 Q → ∀ L, n + 1 ≤ L → O.le e (cc K Q L n)
  | 0 => by
    obtain ⟨e, he, H⟩ := cc_lowU K O h1 h10 q0 hq 0
    refine ⟨e, he, fun n hn => ?_⟩
    cases n with
    | zero => exact H
    | succ n => exact absurd hn (Nat.not_succ_le_zero n)
  | N + 1 => by
    obtain ⟨e, he, H⟩ := cc_lowU K O h1 h10 q0 hq (N + 1)
    obtain ⟨e', he', H'⟩ := low_all q0 hq N
    obtain ⟨x, hx, a, b⟩ := pmin K O _ _ he he'
    refine ⟨x, hx, fun n hn Q hQ L hL => ?_⟩
    cases Nat.lt_or_ge N n with
    | inl h =>
      have en : n = N + 1 := Nat.le_antisymm hn h
      subst en
      exact O.le_trans _ _ _ a (H Q hQ L hL)
    | inr h => exact O.le_trans _ _ _ b (H' n h Q hQ L hL)

/-- the crossover search of ym/VLrClose.cross with the bound on its result -/
theorem cross2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (δ : R) : ∀ N, O.le K.one (K.mul (cN K N) δ) →
    ∃ k, k ≤ N ∧ O.le (K.mul (cN K k) δ) K.one ∧ O.le K.one (K.mul (cN K (k + 1)) δ)
  | 0, h => absurd (O.le_antisymm _ _ (O.le_trans _ _ _ h (R2aAbs.leq K O _ _ (by show K.mul K.zero δ = K.zero; lib_ring))) h1) h10
  | N + 1, h => by
    cases O.le_total (K.mul (cN K N) δ) K.one with
    | inl a => exact ⟨N, Nat.le_succ N, a, h⟩
    | inr a =>
      obtain ⟨k, hk, b, c⟩ := cross2 h1 h10 δ N a
      exact ⟨k, Nat.le_succ_of_le hk, b, c⟩

include h1 h10 in
theorem row_low' (Q D ε X : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (M n : Nat) (hε : O.le K.zero ε)
    (hX : O.le (cc K Q M n) X) (hD : O.le (K.mul ε X) D)
    (hc0 : O.le K.zero (cc K Q M n)) (ht : O.le (hs K Q D n) (TT K Q (cc K Q M) n)) : RowE K O Q ε M n := by
  have kpp := kp_pos K O h1 h10 Q hQ
  have q3' := VHPart.le_sub K O _ _ (Tail.pw_le_one K O h1 Q hQ.1 hQ1 3)
  have hf := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 (n + 2)) (ThetaDup5.pw_nn K O Q hQ.1 h1 (2 * n))
  have b := O.mul_nonneg _ _ hf (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hD)
    (O.mul_nonneg _ _ hε (VHPart.le_sub K O _ _ hX))) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hε hc0) q3'))
  unfold RowE
  apply VThetaLo.le_of_sub_nn K O
  apply B2Box.nn_cancel K O _ _ kpp
  refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ht) b) (R2aAbs.leq K O _ _ ?_)
  unfold hs TT
  rw [cc_hc, cc_hc, GKS.pwR_add K Q (2 * n) 3]
  generalize hc K Q M n = x
  generalize hc K Q M (n + 1) = y
  generalize kp K Q = κ
  generalize cN K (n + 2) = a
  generalize cN K (n + 1) = a'
  generalize pwR K Q (2 * n) = u
  generalize pwR K Q 3 = v
  lib_ring

include h1 h10 in
theorem row_mid' (Q ε μ : R) (hQ : YMChain.Pos K O Q) (hQ1 : O.le Q K.one) (M n : Nat) (hμ : O.le K.zero μ)
    (hμu : O.le μ (K.add K.one (K.neg Q))) (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))))
    (hη : O.le K.one (K.mul (K.add K.one μ) (K.add K.one (K.neg ε)))) (hε1 : O.le K.zero (K.add K.one (K.neg ε)))
    (hC : O.le K.zero (hc K Q M (n + 1))) : RowE K O Q ε M n := by
  have r := row_mu K O h1 h10 Q μ hQ.1 hQ1 hQ.2 n M hμ hμu hk
  have a := O.mul_le_mul_right _ _ _ r hε1
  have b := O.mul_le_mul_right _ _ _ hη (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (n + 1)) hC)
  unfold RowE
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))))
  · lib_ring
  · unfold HeatHalfMu.bm
    lib_ring
  · lib_ring

include h1 h10 in
/-- **the strict row, uniformly in 19/20 ≤ Q ≤ P0** -/
theorem row_uni (F : OField.OF K O) (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C)
    (P0 : R) (hP0 : O.le K.zero P0) (hdP : YMChain.Pos K O (K.add K.one (K.neg P0))) :
    ∃ ε J, YMChain.Pos K O ε ∧ O.le (K.mul (cN K 2) ε) K.one ∧
      ∀ Q, O.le (cN K 19) (K.mul (cN K 20) Q) → O.le Q P0 → ∀ M, J ≤ M → ∀ n, RowE K O Q ε M n := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hdP.1
  have hw0 := VThUni.x_pos K O P0 hP0 hdP
  obtain ⟨q0, hq0, eq0⟩ := pdiv K O h10 F (cN K 19) (cN K 20) (B2Box.pos_succ K O h1 h10 18) (B2Box.pos_succ K O h1 h10 19)
  obtain ⟨R0, WU⟩ := VThUni.wd_uni K O h1 h10 harch F P0 hP0 hdP
  obtain ⟨N0, hN0⟩ := harch _ K.one hdP.1 hdP.2
  have hN' : O.le K.one (K.mul (cN K N0) (K.add K.one (K.neg P0))) := by
    cases O.le_total K.one (K.mul (cN K N0) (K.add K.one (K.neg P0))) with
    | inl a => exact a
    | inr a => exact absurd a hN0
  obtain ⟨μ, hμ, eμ⟩ := pdiv K O h10 F _ (cN K (N0 + 3)) hdP (B2Box.pos_succ K O h1 h10 (N0 + 2))
  have hμ0 : O.le μ (K.add K.one (K.neg P0)) := by
    refine lby K O _ _ _ (O.mul_nonneg _ _ (c (N0 + 2)) hμ.1) ?_
    rw [← eμ, show cN K (N0 + 3) = K.add K.one (cN K (N0 + 2)) from rfl]
    lib_ring
  have m1 : O.le μ K.one := O.le_trans _ _ _ hμ0 (lby K O _ _ _ hP0 (by lib_ring))
  obtain ⟨e, he, E⟩ := low_all K O h1 h10 q0 hq0 (N0 + 3)
  have pp := VLrSeq.pos_pwR K O h1 h10 q0 hq0
  obtain ⟨x1, hx1, a1, a2⟩ := pmin K O _ _ (B2Box.pos_mul K O _ _ (pp 3) hw0)
    (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (pp 2) (B2Box.pos_mul K O _ _ (pp 2) (pp 2))) hw0)
  obtain ⟨x3, hx3, a5, a6⟩ := pmin K O _ _ hx1 (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hμ (pp 3)) he)
  obtain ⟨D, hD, eD⟩ := pdiv K O h10 F x3 (cN K 4) hx3 (B2Box.pos_succ K O h1 h10 3)
  obtain ⟨B, hB, eB⟩ := pdiv K O h10 F (cN K 4) _ (B2Box.pos_succ K O h1 h10 3) (B2Box.pos_mul K O _ _ hdP hw0)
  have hX : YMChain.Pos K O (K.mul (cN K (N0 + 2)) B) := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 (N0 + 1)) hB
  obtain ⟨y1, hy1, ey1⟩ := pdiv K O h10 F μ (cN K 2) hμ (B2Box.pos_succ K O h1 h10 1)
  obtain ⟨y2, hy2, ey2⟩ := pdiv K O h10 F D _ hD hX
  obtain ⟨ε, hε, b1, b2⟩ := pmin K O _ _ hy1 hy2
  have ε2 : O.le (K.mul (cN K 2) ε) μ := by
    rw [← ey1]
    exact N0CellC.mul_le_l K O _ _ _ (c 2) b1
  have εX : O.le (K.mul ε (K.mul (cN K (N0 + 2)) B)) D := by
    refine O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ b2 hX.1) (R2aAbs.leq K O _ _ ?_)
    rw [← ey2]
    lib_ring
  have ε21 := O.le_trans _ _ _ ε2 m1
  have ε1 : O.le K.zero (K.add K.one (K.neg ε)) := by
    refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ε21) hε.1) (R2aAbs.leq K O _ _ ?_)
    unfold cN
    ring_z
  have g1 : O.le K.one (K.mul (K.add K.one μ) (K.add K.one (K.neg ε))) := by
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ ε2) (O.mul_nonneg _ _ hε.1 (VHPart.le_sub K O _ _ m1))) ?_
    unfold cN
    ring_z
  refine ⟨ε, N0 + 7 + R0, hε, ε21, fun Q h19 hQP M hJ n => ?_⟩
  -- the point Q
  have hqQ : O.le q0 Q := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O (cN K 20) _ (B2Box.pos_succ K O h1 h10 19)
    refine O.le_trans _ _ _ (VHPart.le_sub K O _ _ h19) (R2aAbs.leq K O _ _ ?_)
    rw [← eq0]
    lib_ring
  have hQ0 : O.le K.zero Q := O.le_trans _ _ _ hq0.1 hqQ
  have hQn : Q ≠ K.zero := fun z => hq0.2 (O.le_antisymm _ _ (by rw [← z]; exact hqQ) hq0.1)
  have hQ : YMChain.Pos K O Q := ⟨hQ0, hQn⟩
  have hQ1 : O.le Q K.one := O.le_trans _ _ _ hQP hP1
  have hd := VThUni.sub_pos K O Q P0 hQP hdP
  have dd : O.le (K.add K.one (K.neg P0)) (K.add K.one (K.neg Q)) :=
    lby K O _ _ _ (VHPart.le_sub K O _ _ hQP) (by lib_ring)
  obtain ⟨r, s, w, C⟩ : ∃ r s w, Cx K O Q r s w := ⟨_, _, _, VLrClose.par_cx K O h1 h10 F Q hQ0 hQn hd h19⟩
  have cx := ctx K O h1 h10 Q r s w C
  have hwp := cx.2.2.2.2.1
  have ww : O.le (K.add K.one (K.neg (K.mul P0 P0))) w := O.le_trans _ _ _ (VThUni.x_mono K O Q P0 hQ0 hQP) cx.2.2.1
  have W := fun r' hr => WU Q r s w hQP C r' hr
  obtain ⟨k, kN, k1, k2⟩ := cross2 K O h1 h10 _ N0 (O.le_trans _ _ _ hN' (N0CellC.mul_le_l K O _ _ _ (c N0) dd))
  have hμu : O.le μ (K.add K.one (K.neg Q)) := O.le_trans _ _ _ hμ0 dd
  have hk3 : O.le K.one (K.mul (cN K (k + 3)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))) := by
    have km := O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.add_le_add_right kN 3)) hμ.1
    rw [eμ] at km
    refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ k2) hd.1)
      (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ dd) (VHPart.le_sub K O _ _ km))) ?_
    rw [show cN K (k + 3) = K.add K.one (K.add K.one (cN K (k + 1))) from rfl]
    lib_ring
  have hkn : ∀ n, k + 2 ≤ n → O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ))) := fun n hn =>
    O.le_trans _ _ _ hk3 (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _ (Nat.succ_le_succ hn)) (VHPart.le_sub K O _ _ hμu))
  have hM : k + 7 + R0 ≤ M := Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right kN 7) R0) hJ
  have cnn := cc_nn K O h1 Q hQ0 M
  cases Nat.lt_or_ge n (k + 2) with
  | inr hn =>
    refine row_mid' K O h1 h10 Q ε μ hQ hQ1 M n hμ.1 hμu (hkn n hn) g1 ε1 ?_
    have t := cnn (n + 1)
    rw [cc_hc] at t
    exact B2Box.nn_cancel K O _ _ (kp_pos K O h1 h10 Q hQ) t
  | inl hn =>
    have hn1 : n ≤ k + 1 := Nat.le_of_lt_succ hn
    obtain ⟨t, ht⟩ := VQChunk.le_ex hM
    have hLb : M = k + 2 + R0 + t + 1 + 4 := by rw [ht]; lib_nat
    have D4 : ∀ z, O.le x3 z → O.le (K.mul (cN K 4) D) z := fun z hz => by rw [eD]; exact hz
    have qm := VTh3Lo.mono K O h1 q0 Q hq0.1 hqQ
    have qn := fun m => ThetaDup5.pw_nn K O Q hQ0 h1 m
    have z1 := MKDecFlow.mul_mono K O _ _ _ _ (pp 3).1 hwp.1 (qm 3) ww
    have z2a := MKDecFlow.mul_mono K O _ _ _ _ (pp 2).1 (qn 2) (qm 2) (qm 2)
    have z2b := MKDecFlow.mul_mono K O _ _ _ _ (pp 2).1 (O.mul_nonneg _ _ (qn 2) (qn 2)) (qm 2) z2a
    have z2 := MKDecFlow.mul_mono K O _ _ _ _ (B2Box.pos_mul K O _ _ (pp 2) (B2Box.pos_mul K O _ _ (pp 2) (pp 2))).1 hwp.1 z2b ww
    have z3 := O.mul_le_mul_right _ _ _ (N0CellC.mul_le_l K O _ _ _ hμ.1 (qm 3)) he.1
    have st := start_box K O h1 h10 F Q r s w C (k + 2 + R0 + t) (W _ (Nat.le_trans (Nat.le_add_left R0 (k + 2)) (Nat.le_add_right _ t))) D
      (D4 _ (O.le_trans _ _ _ a5 (O.le_trans _ _ _ a1 z1))) (D4 _ (O.le_trans _ _ _ a5 (O.le_trans _ _ _ a2 z2))) hD.1
    rw [← hLb] at st
    have k4 : k + 3 + 1 ≤ M := Nat.le_trans (by
      rw [show k + 7 + R0 = k + 3 + 1 + (3 + R0) by lib_nat]
      exact Nat.le_add_right _ _) hM
    have hE : ∀ m, (m = k + 2 ∨ m = k + 3) → O.le (hs K Q D m) (TT K Q (cc K Q M) m) := by
      intro m hm
      cases hm with
      | inl em =>
        subst em
        exact end_box K O h1 h10 Q μ D e hQ hQ1 (k + 2) M hμ.1 hμu (hkn _ (Nat.le_refl _)) hD.1
          (D4 _ (O.le_trans _ _ _ a6 z3)) (E _ (Nat.le_trans (Nat.le_succ _) (Nat.add_le_add_right kN 3)) Q hqQ M (Nat.le_trans (Nat.le_succ _) k4))
      | inr em =>
        subst em
        exact end_box K O h1 h10 Q μ D e hQ hQ1 (k + 3) M hμ.1 hμu (hkn _ (Nat.le_succ _)) hD.1
          (D4 _ (O.le_trans _ _ _ a6 z3)) (E _ (Nat.add_le_add_right kN 3) Q hqQ M k4)
    have mg := box_margin K O h1 h10 F Q r s w C R0 W k k1 k2 D M hM st.1 st.2.1 hE n hn1
    have tt := VLrBoxT.box_tt K O h1 h10 F Q r s w C R0 W k k1 k2 M hM
    have ub := cn_ub K O h1 h10 Q hQ0 hQ1 (cc K Q M) cnn tt n
    have c0B : O.le (cc K Q M 0) B := by
      have dw := MKDecFlow.mul_mono K O _ _ _ _ hdP.1 hwp.1 dd ww
      apply VThetaLo.le_of_sub_nn K O
      apply B2Box.nn_cancel K O _ _ (B2Box.pos_mul K O _ _ hdP hw0)
      refine O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ st.2.2)
        (O.mul_nonneg _ _ (VHPart.le_sub K O _ _ dw) (cnn 0))) (R2aAbs.leq K O _ _ ?_)
      rw [← eB]
      lib_ring
    have cX : O.le (cc K Q M n) (K.mul (cN K (N0 + 2)) B) :=
      O.le_trans _ _ _ ub (O.le_trans _ _ _ (O.mul_le_mul_right _ _ _ (GaussMom.cN_mono K O h1 _ _
        (Nat.le_trans (Nat.succ_le_succ hn1) (Nat.add_le_add_right kN 2))) (cnn 0))
        (N0CellC.mul_le_l K O _ _ _ (c (N0 + 2)) c0B))
    exact row_low' K O h1 h10 Q D ε _ hQ hQ1 M n hε.1 cX εX (cnn n) mg

end HeatUni

#print axioms HeatUni.wgt_mono
#print axioms HeatUni.cc_lowU
#print axioms HeatUni.low_all
#print axioms HeatUni.cross2
#print axioms HeatUni.row_low'
#print axioms HeatUni.row_mid'
#print axioms HeatUni.row_uni

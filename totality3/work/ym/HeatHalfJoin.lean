/-
  ym/HeatHalfJoin — T45, MK-dec step M7b: the strict gain of one heat-kernel product reduced to finitely many levels.
  At P = P0 the two-slope list T(P0²; P0⁴) is the heat list hl P0, so HeatHalf is the family of row inequalities
      (n+1) C_{n+1} ≤ (n+2) P0^{2n+3} η^{w(n)} C_n,      C = the product of the heat list with itself.
    heat_list   T (P0⁴) L (P0²) N = hl P0 (N+3)
    ratio_eta   the u-ratios of T (P0²) L (η P0): P0^{2n+3} η^{w(n)}
    row_high    the row at n ≥ L, from HeatHalfMu, when (L+1)(1 − P0 − μ) ≥ 1 and (1 + μ) η^{2L+3} ≥ 1
    heat_join   HeatLow (the rows n < L, every truncation) ⇒ MKSplit.HeatHalf
  Status: HeatLow is a hypothesis (open).  Lean 4 core only, no axioms.
-/
import ym.MKSplit
import ym.HeatHalfMu
import ym.HeatHalfC

namespace HeatHalfJoin

open YMChain LinkIntegral SU2Char UVRec HeatPair HeatR MigdalCone SecondRingC1 HeatLR7 MKDecFlow MKHalf MKSplit

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the product coefficient of the heat list of length M -/
def hc (Q : R) (M n : Nat) : R := cgc K (hl K Q M) (hl K Q M) n

/-- one row with the gain η^{w(n)} -/
def Row (P0 η : R) (L M n : Nat) : Prop :=
  O.le (K.mul (cN K (n + 1)) (hc K P0 M (n + 1)))
    (K.mul (cN K (n + 2)) (K.mul (K.mul (pwR K P0 (2 * n + 3)) (pwR K η (wt L n))) (hc K P0 M n)))

/-- **the rows below L** (hypothesis) -/
def HeatLow (P0 : R) (L : Nat) (η : R) : Prop :=
  ∀ N : Nat, L ≤ N → FlowAll.Long K O (K.mul P0 P0) (N + 1) → ∀ n, n < L → Row K O P0 η L (N + 3) n

theorem listF_ext (f g : Nat → R) (h : ∀ k, f k = g k) : ∀ n i, ListRow.listF f i n = ListRow.listF g i n
  | 0, _ => rfl
  | n + 1, i => by
    show f i :: ListRow.listF f (i + 1) n = g i :: ListRow.listF g (i + 1) n
    rw [h i, listF_ext f g h n (i + 1)]

theorem step_const (a b : R) (h : a = b) : ∀ L k, MonoRef.step a b L k = b
  | 0, _ => rfl
  | _ + 1, 0 => h
  | L + 1, k + 1 => step_const a b h L k

/-- constant ratio-of-ratios p²: r_k = p^(2k+3) -/
theorem rs_heat (p b : R) (hb : K.mul p p = b) (L : Nat) : ∀ k, rT K b L p k = pwR K p (2 * k + 3)
  | 0 => by
    show K.mul (K.mul p p) p = K.mul (K.mul (K.mul K.one p) p) p
    lib_ring
  | k + 1 => by
    show K.mul (MonoRef.step (K.mul p p) b L k) (rT K b L p k) = K.mul (K.mul (pwR K p (2 * k + 3)) p) p
    rw [step_const _ _ hb L k, rs_heat p b hb L k, ← hb]
    lib_ring

theorem us_heat (p b : R) (hb : K.mul p p = b) (L : Nat) : ∀ k, MonoRef.us K (rT K b L p) k = pwR K p (k * (k + 2))
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | k + 1 => by
    show K.mul (rT K b L p k) (MonoRef.us K (rT K b L p) k) = _
    rw [rs_heat K p b hb L k, us_heat p b hb L k, show (k + 1) * (k + 1 + 2) = k * (k + 2) + (2 * k + 3) by lib_nat,
      GKS.pwR_add K p (k * (k + 2)) (2 * k + 3)]
    lib_ring

/-- **the list T (P0⁴) L (P0²) N is the heat list** -/
theorem heat_list (P0 : R) (L N : Nat) : T K (f4 K P0) L (K.mul P0 P0) N = hl K P0 (N + 3) := by
  show ListRow.listF (fun k => K.mul (cN K (k + 1)) (MonoRef.us K (rT K (f4 K P0) L (K.mul P0 P0)) k)) 0 (N + 3)
    = ListRow.listF (Hh K P0) 0 (N + 3)
  apply listF_ext
  intro k
  show K.mul (cN K (k + 1)) (MonoRef.us K (rT K (f4 K P0) L (K.mul P0 P0)) k) = K.mul (cN K (k + 1)) (pwR K (K.mul P0 P0) (k * (k + 2)))
  rw [us_heat K (K.mul P0 P0) (f4 K P0) rfl L k]

/-- **the u-ratios of the target list** -/
theorem ratio_eta (P0 η : R) (L : Nat) : ∀ n,
    rT K (K.mul P0 P0) L (K.mul η P0) n = K.mul (pwR K P0 (2 * n + 3)) (pwR K η (wt L n))
  | 0 => by
    rw [wt0]
    show K.mul (K.mul (K.mul η P0) (K.mul η P0)) (K.mul η P0)
      = K.mul (K.mul (K.mul (K.mul K.one P0) P0) P0) (K.mul (K.mul (K.mul K.one η) η) η)
    lib_ring
  | n + 1 => by
    have ih := ratio_eta P0 η L n
    show K.mul (MonoRef.step (K.mul (K.mul η P0) (K.mul η P0)) (K.mul P0 P0) L n) (rT K (K.mul P0 P0) L (K.mul η P0) n)
      = K.mul (K.mul (K.mul (pwR K P0 (2 * n + 3)) P0) P0) (pwR K η (wt L (n + 1)))
    cases wt_step (R := R) L n with
    | inl h =>
      rw [h.1, h.2, ih]
      show _ = K.mul (K.mul (K.mul (pwR K P0 (2 * n + 3)) P0) P0) (K.mul (K.mul (pwR K η (wt L n)) η) η)
      lib_ring
    | inr h =>
      rw [h.1, h.2, ih]
      lib_ring

theorem wt_ge : ∀ L n, L ≤ n → wt L n = 2 * L + 3
  | 0, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | L + 1, n + 1, h => by
    show wt L n + 2 = 2 * (L + 1) + 3
    rw [wt_ge L n (Nat.le_of_succ_le_succ h)]
    lib_nat

/-- HeatHalfMu with the common factor 4 q² removed -/
theorem row_mu (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q μ : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one)
    (hQn : Q ≠ K.zero) (n M : Nat) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg Q)))
    (hk : O.le K.one (K.mul (cN K (n + 1)) (K.add (K.add K.one (K.neg Q)) (K.neg μ)))) :
    O.le (K.mul (HeatHalfMu.bm K μ (n + 1)) (hc K Q M (n + 1)))
      (K.mul (cN K (n + 2)) (K.mul (pwR K Q (2 * n + 3)) (hc K Q M n))) := by
  have qq0 : O.le K.zero (K.mul Q Q) := O.mul_nonneg _ _ hQ0 hQ0
  have qqn : K.mul Q Q ≠ K.zero := nz_mul K O Q Q hQ0 hQ0 hQn hQn
  have q2 : pwR K (K.mul Q Q) 2 = K.mul (K.mul K.one (K.mul Q Q)) (K.mul Q Q) := rfl
  have c4 := N0CellD.one_le_cN K O h1 4 (by decide)
  have c4n := N0CellD.ne_of_one_le K O h1 h10 _ c4
  have c0 : O.le K.zero (K.mul (cN K 4) (pwR K (K.mul Q Q) 2)) :=
    O.mul_nonneg _ _ (O.le_trans _ _ _ h1 c4) (ThetaDup5.pw_nn K O _ qq0 h1 2)
  have cn : K.mul (cN K 4) (pwR K (K.mul Q Q) 2) ≠ K.zero := by
    rw [q2, K.one_mul]
    exact nz_mul K O _ _ (O.le_trans _ _ _ h1 c4) (O.mul_nonneg _ _ qq0 qq0) c4n (nz_mul K O _ _ qq0 qq0 qqn qqn)
  obtain ⟨p, hp | hp⟩ := parity n
  · subst hp
    have h : O.le (K.mul (HeatHalfMu.bm K μ (2 * p + 1)) (K.mul (cN K 4) (K.mul (hc K Q M (2 * p + 1)) (pwR K (K.mul Q Q) 2))))
        (K.mul (cN K (2 * p + 2)) (K.mul (pwR K Q (4 * p + 3)) (K.mul (cN K 4) (K.mul (hc K Q M (2 * p)) (pwR K (K.mul Q Q) 2))))) :=
      HeatHalfMu.lr_halfE K O h1 h10 Q μ hQ0 hQ1 p M hμ hμu hk
    rw [show 2 * (2 * p) + 3 = 4 * p + 3 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · lib_ring
  · subst hp
    have h : O.le (K.mul (HeatHalfMu.bm K μ (2 * p + 1 + 1)) (K.mul (cN K 4) (K.mul (hc K Q M (2 * p + 1 + 1)) (pwR K (K.mul Q Q) 2))))
        (K.mul (cN K (2 * p + 1 + 2)) (K.mul (pwR K Q (4 * p + 5)) (K.mul (cN K 4) (K.mul (hc K Q M (2 * p + 1)) (pwR K (K.mul Q Q) 2))))) :=
      HeatHalfMu.lr_halfO K O h1 h10 Q μ hQ0 hQ1 p M hμ hμu hk
    rw [show 2 * (2 * p + 1) + 3 = 4 * p + 5 by lib_nat]
    apply O.pos_cancel _ _ _ c0 cn
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ h (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · lib_ring

theorem hc_nn (h1 : O.le K.zero K.one) (F : OField.OF K O) (Q : R) (N n : Nat)
    (g : L1Full.Good K O (L1Full.prodL K (hl K Q (N + 3)) (N + 1))) : O.le K.zero (hc K Q (N + 3) n) := by
  have h := g.1 n
  rw [L1Full.co_prodL K (hl K Q (N + 3)) (N + 1) (len_hl K Q (N + 3)) n] at h
  exact h

/-- **the rows from L on** -/
theorem row_high (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 η μ : R) (L M n : Nat) (hP0 : O.le K.zero P0)
    (hP1 : O.le P0 K.one) (hP0n : P0 ≠ K.zero) (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg P0)))
    (hk : O.le K.one (K.mul (cN K (L + 1)) (K.add (K.add K.one (K.neg P0)) (K.neg μ))))
    (hη : O.le K.one (K.mul (K.add K.one μ) (pwR K η (2 * L + 3)))) (hη0 : O.le K.zero η)
    (hC : O.le K.zero (hc K P0 M (n + 1))) (hn : L ≤ n) : Row K O P0 η L M n := by
  have hk' := O.le_trans _ _ _ hk (O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ (Nat.succ_le_succ hn)) (AltSum.le_sub K O _ _ hμu))
  have r := row_mu K O h1 h10 P0 μ hP0 hP1 hP0n n M hμ hμu hk'
  have e0 := ThetaDup5.pw_nn K O η hη0 h1 (2 * L + 3)
  have a := O.mul_le_mul_right _ _ _ r e0
  have b := O.mul_le_mul_right _ _ _ hη (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 (n + 1)) hC)
  unfold Row
  rw [wt_ge L n hn]
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ b (O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_)
    (O.le_trans _ _ _ a (N0Close.le_eq K O _ _ ?_))))
  · lib_ring
  · unfold HeatHalfMu.bm
    lib_ring
  · lib_ring

/-- **HeatHalf from its rows below L** -/
theorem heat_join (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (P0 η μ : R) (L : Nat)
    (hP0 : O.le K.zero P0) (hP0n : P0 ≠ K.zero) (hP1 : O.le P0 K.one) (hd : YMChain.Pos K O (K.add K.one (K.neg (K.mul P0 P0))))
    (hη : O.le K.zero η) (hηn : η ≠ K.zero) (hη1 : O.le η K.one)
    (hμ : O.le K.zero μ) (hμu : O.le μ (K.add K.one (K.neg P0)))
    (hk : O.le K.one (K.mul (cN K (L + 1)) (K.add (K.add K.one (K.neg P0)) (K.neg μ))))
    (hg : O.le K.one (K.mul (K.add K.one μ) (pwR K η (2 * L + 3))))
    (H : HeatLow K O P0 L η) : HeatHalf K O F P0 L η := by
  intro N hLN hl'
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have s1 := long_sq K O h1 _ b0 hd
  have up : N + 1 ≤ 2 * N + 2 + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right N (N + 2)) (Nat.le_of_eq (by lib_nat)))
  have hl2 := FlowAll.long_mono K O h1 _ hd _ _ up hl'
  have hL2 := Nat.le_trans hLN (Nat.le_of_succ_le_succ up)
  have shr : O.le (K.mul η P0) P0 :=
    O.le_trans _ _ _ (mul_mono K O η K.one P0 P0 hη hP0 hη1 (O.le_refl _)) (TripleE.le_of_eq' K O _ _ (by lib_ring))
  have ⟨gY, _⟩ := t_good K O F h1 h10 (K.mul P0 P0) (K.mul P0 P0) L N b0 (FlowStep.mul_ne K O F h10 _ _ hP0n hP0n)
    (O.le_refl _) b1 hLN (s1.2 _ hl')
  have ⟨gV, _⟩ := t_good K O F h1 h10 P0 (K.mul η P0) L (2 * N + 2) (O.mul_nonneg _ _ hη hP0) (FlowStep.mul_ne K O F h10 _ _ hηn hP0n)
    shr hP1 hL2 hl2
  have gB : L1Full.Good K O (L1Full.prodL K (T K (f4 K P0) L (K.mul P0 P0) N) (N + 1)) :=
    L1Full.Good_prod K O _ gY (N + 1) (len_T K _ _ _ _) F
  rw [heat_list K P0 L N] at gB ⊢
  have cn : ∀ m, O.le K.zero (hc K P0 (N + 3) m) := fun m => hc_nn K O h1 F P0 N m gB
  have lB : (L1Full.prodL K (hl K P0 (N + 3)) (N + 1)).length = 2 * N + 2 + 3 := HeatSecondStep.len_prodL K _ _
  have lV : (T K (K.mul P0 P0) L (K.mul η P0) (2 * N + 2)).length = 2 * N + 2 + 3 := len_T K _ _ _ _
  refine FlowCmp.ratio_formB K O F _ _ (2 * N + 2 + 3) lB lV gV gB.1 ?_
  intro n
  cases Nat.lt_or_ge (n + 1) (2 * N + 2 + 3) with
  | inr h =>
    rw [HeatLR.co_out K (L1Full.prodL K (hl K P0 (N + 3)) (N + 1)) (n + 1) (by rw [lB]; exact h)]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.mul_nonneg _ _ (gB.1 n) (gV.1 (n + 1)))
  | inl h =>
    have row : Row K O P0 η L (N + 3) n := by
      cases Nat.lt_or_ge n L with
      | inl hn => exact H N hLN hl' n hn
      | inr hn => exact row_high K O h1 h10 P0 η μ L (N + 3) n hP0 hP1 hP0n hμ hμu hk hg hη (cn (n + 1)) hn
    have Vn := gV.1 n
    rw [co_in K (K.mul P0 P0) L _ (2 * N + 2) n (Nat.lt_of_succ_lt h)] at Vn
    rw [L1Full.co_prodL K _ (N + 1) (len_hl K P0 (N + 3)), L1Full.co_prodL K _ (N + 1) (len_hl K P0 (N + 3)),
      co_in K (K.mul P0 P0) L _ (2 * N + 2) (n + 1) h, co_in K (K.mul P0 P0) L _ (2 * N + 2) n (Nat.lt_of_succ_lt h)]
    show O.le (K.mul (hc K P0 (N + 3) (n + 1)) (K.mul (cN K (n + 1)) (MonoRef.us K (rT K (K.mul P0 P0) L (K.mul η P0)) n)))
      (K.mul (hc K P0 (N + 3) n) (K.mul (cN K (n + 2)) (K.mul (rT K (K.mul P0 P0) L (K.mul η P0) n)
        (MonoRef.us K (rT K (K.mul P0 P0) L (K.mul η P0)) n))))
    rw [ratio_eta K P0 η L n]
    have rq : ∀ k, O.le K.zero (rT K (K.mul P0 P0) L (K.mul η P0) k) := fun k => by
      rw [ratio_eta K P0 η L k]
      exact O.mul_nonneg _ _ (ThetaDup5.pw_nn K O P0 hP0 h1 _) (ThetaDup5.pw_nn K O η hη h1 _)
    have un := MonoRef.us_nn K O h1 _ rq n
    have s := O.mul_le_mul_right _ _ _ row un
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · lib_ring

end HeatHalfJoin

#print axioms HeatHalfJoin.listF_ext
#print axioms HeatHalfJoin.step_const
#print axioms HeatHalfJoin.rs_heat
#print axioms HeatHalfJoin.us_heat
#print axioms HeatHalfJoin.heat_list
#print axioms HeatHalfJoin.ratio_eta
#print axioms HeatHalfJoin.wt_ge
#print axioms HeatHalfJoin.row_mu
#print axioms HeatHalfJoin.hc_nn
#print axioms HeatHalfJoin.row_high
#print axioms HeatHalfJoin.heat_join

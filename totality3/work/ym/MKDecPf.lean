/-
  ym/MKDecPf — T45, MK-dec: **the 4D SU(2) Migdal–Kadanoff flow runs into strong coupling from every two-slope start P0 < 1**, no open hypothesis.
    rT_scale    the u-ratios of T(ηP) are η^{wt} times those of T(P)
    half_ex     HalfGain of ym/MKHalf holds for every P0 < 1, every long L, and every η with η^{2L+3} ≥ 1 − ε
    mkdec       **for 0 < P0 < 1 there are L, N1 such that every flow below the reference T(P0⁴) of length N0 ≥ N1
                has x_1 ≤ 2 ε x_0 after finitely many steps, for every ε > 0**
  Status: this is a statement about the Migdal–Kadanoff recursion (a list recursion), not about the lattice measure itself.
  Hypothesis on the ordered field: Archimedean.  Lean 4 core only, no axioms.
-/
import ym.TwoSlopeSmall

namespace MKDecPf

open YMChain LinkIntegral SU2Char HeatPair MKDecFlow MKHalf MKSplit HeatHalfJoin HeatLowPf TwoSlopeSmall

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem rT_scale (b : R) (L : Nat) (η P : R) (n : Nat) : rT K b L (K.mul η P) n = K.mul (pwR K η (wt L n)) (rT K b L P n) := by
  have h := rs_pow K b L η K.one P n
  rw [LinkIntegral.pw_one' K, show K.mul P η = K.mul η P by lib_ring, show K.mul P K.one = P by lib_ring] at h
  rw [← h]
  lib_ring

section main
variable (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
  (harch : ∀ δ C : R, O.le K.zero δ → δ ≠ K.zero → ∃ n : Nat, ¬ O.le (K.mul (cN K n) δ) C) (P0 : R) (hP0 : O.le K.zero P0)
  (hd : YMChain.Pos K O (K.add K.one (K.neg P0)))

include h1 in
theorem sq_pos (x : R) (hx : O.le K.zero x) (h : YMChain.Pos K O (K.add K.one (K.neg x))) :
    YMChain.Pos K O (K.add K.one (K.neg (K.mul x x))) :=
  pos_ge K O _ _ h (UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ hx h.1) (by lib_ring))

include F h1 h10 harch hP0 hd in
/-- **the gain of one product, for every P0 < 1** -/
theorem half_ex : ∃ ε L1, YMChain.Pos K O ε ∧ O.le (K.mul (cN K 2) ε) K.one ∧ ∀ L η, L1 ≤ L → O.le K.zero η → η ≠ K.zero → O.le η K.one →
    O.le (K.add K.one (K.neg ε)) (pwR K η (2 * L + 3)) → HalfGain K O F P0 L η := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨μ, L1, hμ, H⟩ := all_ex K O F h1 h10 harch P0 hP0 hd
  obtain ⟨ν, hν, νμ, ν1⟩ := pmin K O _ _ hμ (⟨h1, h10⟩ : YMChain.Pos K O K.one)
  obtain ⟨ε, hε, eε⟩ := pdiv K O h10 F ν (cN K 2) hν (B2Box.pos_succ K O h1 h10 1)
  rw [← eε] at νμ ν1
  refine ⟨ε, L1, hε, ν1, fun L η hL hη hηn hη1 hηε P N hP hPn hPP hLN hl => ?_⟩
  have c := fun k => B2Box.cN_nn K O h1 k
  have hdd := sq_pos K O h1 P0 hP0 hd
  have up : N + 1 ≤ 2 * N + 2 + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right N (N + 2)) (Nat.le_of_eq (by lib_nat)))
  have hl2 := FlowAll.long_mono K O h1 _ hdd _ _ up hl
  have hL2 := Nat.le_trans hLN (Nat.le_of_succ_le_succ up)
  have q0 := O.mul_nonneg _ _ hη hP
  have qP : O.le (K.mul η P) P0 := O.le_trans _ _ _ (mul_mono K O η K.one P P hη hP hη1 (O.le_refl _))
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) hPP)
  have ⟨gU, _⟩ := t_good K O F h1 h10 P0 (K.mul η P) L (2 * N + 2) q0 (FlowStep.mul_ne K O F h10 _ _ hηn hPn) qP hP1 hL2 hl2
  refine FlowCmp.ratio_formB K O F _ _ (2 * N + 2 + 1 + 2) (HeatSecondStep.len_prodL K _ (N + 1)) (len_T K _ _ _ _) gU
    (fun k => co_nn K O h1 P0 hP0 hd P L N k hP hPP) (fun n => ?_)
  have A0 := co_nn K O h1 P0 hP0 hd P L N n hP hPP
  have A1 := co_nn K O h1 P0 hP0 hd P L N (n + 1) hP hPP
  cases Nat.lt_or_ge (n + 1) (2 * N + 2 + 3) with
  | inr h =>
    have z : co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1) = K.zero :=
      HeatLR.co_out K _ _ (by rw [HeatSecondStep.len_prodL K _ (N + 1)]; exact h)
    rw [z]
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.mul_nonneg _ _ A0 (gU.1 (n + 1)))
  | inl h =>
    have r := H P L n N ⟨hP, hPn⟩ hPP hL hLN
    have w0 := ThetaDup5.pw_nn K O η hη h1 (wt L n)
    have w1 := O.le_trans _ _ _ hηε (ConeBound.pw_anti K O h1 η hη hη1 _ _ (wt_le L n))
    -- 1 ≤ (1 + μ) η^wt
    have m1 := UVRec.nn_add K O _ _ h1 hμ.1
    have g : O.le K.one (K.mul (K.add K.one μ) (pwR K η (wt L n))) := by
      have s1 := O.mul_nonneg _ _ m1 (UVRec.to_sub K O _ _ w1)
      have e1 : O.le K.zero (K.add K.one (K.neg ε)) := by
        refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ ν1) hε.1) (R2aAbs.leq K O _ _ ?_)
        unfold cN
        ring_z
      have s2 := O.mul_nonneg _ _ (UVRec.to_sub K O _ _ νμ) e1
      have s3 := O.mul_nonneg _ _ hε.1 (UVRec.to_sub K O _ _ ν1)
      refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ s1 s2) s3) ?_
      generalize pwR K η (wt L n) = w
      unfold cN
      ring_z
    have us0 : O.le K.zero (MonoRef.us K (rT K (K.mul P0 P0) L (K.mul η P)) n) := by
      have a := gU.1 n
      rw [co_in K _ L _ (2 * N + 2) n (Nat.lt_of_succ_lt h)] at a
      exact B2Box.nn_cancel K O _ _ (B2Box.pos_succ K O h1 h10 n) a
    rw [co_in K _ L _ (2 * N + 2) n (Nat.lt_of_succ_lt h), co_in K _ L _ (2 * N + 2) (n + 1) h,
      show MonoRef.us K (rT K (K.mul P0 P0) L (K.mul η P)) (n + 1)
        = K.mul (rT K (K.mul P0 P0) L (K.mul η P) n) (MonoRef.us K (rT K (K.mul P0 P0) L (K.mul η P)) n) from rfl, rT_scale K _ L η P n]
    have s := O.mul_nonneg _ _ us0 (UVRec.nn_add K O _ _ (O.mul_nonneg _ _ w0 (UVRec.to_sub K O _ _ r))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (n + 1)) A1) (UVRec.to_sub K O _ _ g)))
    refine UVRec.of_cert K O _ _ _ s ?_
    show K.add (K.mul _ (K.mul (cN K (n + 2)) _)) _ = _
    generalize MonoRef.us K (rT K (K.mul P0 P0) L (K.mul η P)) n = u
    generalize co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) (n + 1) = x1
    generalize co K (L1Full.prodL K (T K (f4 K P0) L (K.mul P P) N) (N + 1)) n = x0
    generalize pwR K η (wt L n) = w
    generalize rT K (K.mul P0 P0) L P n = v
    generalize cN K (n + 1) = a
    generalize cN K (n + 2) = b
    lib_ring

include F h1 h10 harch hP0 hd in
/-- the constants of one full step: both products gain with a common L -/
theorem gains : ∃ L ζ η M, O.le K.zero ζ ∧ ζ ≠ K.zero ∧ O.le ζ K.one ∧ O.le K.zero η ∧ η ≠ K.zero ∧ O.le η K.one ∧
    YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ))) ∧ HalfGain K O F (K.mul P0 P0) L (K.mul ζ ζ) ∧ HalfGain K O F P0 L η ∧
    ∀ N0, L + M ≤ N0 → FlowAll.Long K O (K.mul P0 P0) (N0 + 1) := by
  have hdd := sq_pos K O h1 P0 hP0 hd
  obtain ⟨ε1, L1, hε1, e12, H1⟩ := half_ex K O F h1 h10 harch (K.mul P0 P0) (O.mul_nonneg _ _ hP0 hP0) hdd
  obtain ⟨ε2, L2, hε2, e22, H2⟩ := half_ex K O F h1 h10 harch P0 hP0 hd
  obtain ⟨ζ, z0, zn, zd, hz⟩ := eta_ex K O h1 h10 F ε1 hε1 e12 (4 * (L1 + L2) + 5)
  obtain ⟨η, e0, en, ed, he⟩ := eta_ex K O h1 h10 F ε2 hε2 e22 (2 * (L1 + L2) + 2)
  have z1 : O.le ζ K.one := VThetaLo.le_of_sub_nn K O _ _ zd.1
  have η1 : O.le η K.one := VThetaLo.le_of_sub_nn K O _ _ ed.1
  rw [show 4 * (L1 + L2) + 5 + 1 = 2 * (2 * (L1 + L2) + 3) by lib_nat, ← TwoSlopeTail.pw_sq K ζ] at hz
  have G1 := H1 (L1 + L2) (K.mul ζ ζ) (Nat.le_add_right _ _) (O.mul_nonneg _ _ z0 z0) (FlowStep.mul_ne K O F h10 _ _ zn zn)
    (mul_le_one K O h1 _ _ z0 z1 z1) hz
  have G2 := H2 (L1 + L2) η (Nat.le_add_left _ _) e0 en η1 he
  have hθ : YMChain.Pos K O (K.add K.one (K.neg (K.mul η ζ))) :=
    pos_ge K O _ _ ed (UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ e0 zd.1) (by lib_ring))
  obtain ⟨M, hM⟩ := FlowAll.long_ex K O harch (K.mul P0 P0) hdd
  exact ⟨L1 + L2, ζ, η, M, z0, zn, z1, e0, en, η1, hθ, G1, G2, fun N0 hN =>
    FlowAll.long_mono K O h1 _ hdd _ _ (Nat.le_trans (Nat.le_trans (Nat.le_add_left M (L1 + L2)) hN) (Nat.le_succ _)) hM⟩

include F h1 h10 harch hP0 hd in
/-- **every flow below the two-slope reference reaches strong coupling** -/
theorem mkdec (hPn : P0 ≠ K.zero) : ∃ L N1, L ≤ N1 ∧
    ∀ (N0 : Nat), N1 ≤ N0 → ∀ (X : List R), L1Full.Good K O X → FlowStep.ANoninc K O X → X.length = N0 + 1 + 2 →
      FlowCmp.Below K O X (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0) → ∀ ε, YMChain.Pos K O ε →
        ∃ k, O.le (co K (FlowIter.itX K O F X (N0 + 1) k) 1)
          (K.mul (K.add K.one K.one) (K.mul ε (co K (FlowIter.itX K O F X (N0 + 1) k) 0))) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  obtain ⟨L, ζ, η, M, z0, zn, z1, e0, en, e1, hθ, G1, G2, hl⟩ := gains K O F h1 h10 harch P0 hP0 hd
  exact ⟨L, L + M, Nat.le_add_right _ _, fun N0 hN X hXg hXa hXl hb ε hε =>
    enter_half K O F h1 h10 harch P0 ζ η L N0 hP0 hPn hP1 (sq_pos K O h1 P0 hP0 hd) z0 zn z1 e0 en e1 hθ G1 G2
      (Nat.le_trans (Nat.le_add_right _ _) hN) (hl N0 hN) X hXg hXa hXl hb ε hε⟩

include F h1 h10 hP0 hd in
/-- the reference itself is such a start, so the statement is not empty -/
theorem start_ok (hPn : P0 ≠ K.zero) (L N0 : Nat) (hLN : L ≤ N0) (hl : FlowAll.Long K O (K.mul P0 P0) (N0 + 1)) :
    L1Full.Good K O (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0) ∧
      FlowStep.ANoninc K O (T K (K.mul (f4 K P0) (f4 K P0)) L (f4 K P0) N0) := by
  have hP1 : O.le P0 K.one := VThetaLo.le_of_sub_nn K O _ _ hd.1
  have b0 := O.mul_nonneg _ _ hP0 hP0
  have b1 := mul_le_one K O h1 _ _ hP0 hP1 hP1
  have s1 := long_sq K O h1 _ b0 (sq_pos K O h1 P0 hP0 hd)
  have s2 := long_sq K O h1 _ (O.mul_nonneg _ _ b0 b0) s1.1
  have pp := FlowStep.mul_ne K O F h10 _ _ hPn hPn
  exact t_good K O F h1 h10 (f4 K P0) (f4 K P0) L N0 (f4_nn K O _ hP0) (FlowStep.mul_ne K O F h10 _ _ pp pp)
    (O.le_refl _) (mul_le_one K O h1 _ _ b0 b1 b1) hLN (s2.2 _ (s1.2 _ hl))

end main

end MKDecPf

#print axioms MKDecPf.rT_scale
#print axioms MKDecPf.sq_pos
#print axioms MKDecPf.half_ex
#print axioms MKDecPf.gains
#print axioms MKDecPf.mkdec
#print axioms MKDecPf.start_ok

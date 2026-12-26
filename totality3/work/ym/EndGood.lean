/-
  ym/EndGood — T45, MK-start: the two-slope lists are v-good when their last ratio is small.
  ym/MonoRef.two_good asks for a length N with (N+1)(1−b)² ≥ 1, b the second slope.  When b is close to 1 this is far longer than
  the list we compare with.  At the last level the condition Core only needs 2 r² ≤ 1 − b, r the last ratio:
    mono_end   mono_good with the end condition 2 r_{N+1}² ≤ 1 − ρ_N
    two_end    the same for two slopes
    rs_drop    the ratio falls by b per level: r_{k+i} ≤ b^i
    t_end      **T b L p N is v-good and a_n is nonincreasing, for b = (β²)^s, when (β²)^(4M) ≤ e, 2 e² ≤ 1 − β² and 4M ≤ s (N+1−L)**
  Lean 4 core only, no axioms.
-/
import ym.HeatCut
import ym.LenLin

namespace EndGood

open YMChain LinkIntegral SU2Char UVRec MonoRef

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **mono_good with a condition on the last ratio** -/
theorem mono_end (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r0 : R) (ρ : Nat → R) (N j : Nat) (hj : N = j + 1)
    (hr0 : O.le K.zero r0) (hrn : r0 ≠ K.zero) (hρ : ∀ k, O.le K.zero (ρ k)) (hρn : ∀ k, ρ k ≠ K.zero)
    (hρ1 : ∀ k, O.le (ρ k) K.one) (hm : ∀ k, O.le (ρ k) (ρ (k + 1))) (h0 : O.le (K.mul r0 r0) (pwR K (ρ 0) 3))
    (hl : O.le (K.add (K.mul (rs K r0 ρ (N + 1)) (rs K r0 ρ (N + 1))) (K.mul (rs K r0 ρ (N + 1)) (rs K r0 ρ (N + 1)))) (K.add K.one (K.neg (ρ N)))) :
    L1Full.Good K O (refL K r0 ρ N) := by
  have sz := size_all K O h1 r0 ρ hρ hm h0
  refine TuranAll.good_core K O (refL K r0 ρ N) (cut K (N + 3) (us K (rs K r0 ρ))) (cut K (N + 2) (rs K r0 ρ)) (cut K (N + 1) ρ)
    (co_refL K r0 ρ N) (cut_u K (rs K r0 ρ) N) (cut_r K r0 ρ N) h1
    (cut_nn K O _ _ (us_nn K O h1 _ (rs_nn K O r0 ρ hr0 hρ))) ?_ (ρ 0) ?_ ?_
  · intro k hk
    rw [len_refL] at hk
    rw [co_refL, cut_lt K _ _ _ hk]
    exact FlowStep.mul_ne K O F h10 _ _ (cN_ne K O h1 h10 k) (us_ne K O F h10 _ (rs_ne K O F h10 r0 ρ hrn hρn) k)
  · rw [cut_lt K _ _ _ (Nat.zero_lt_succ _), cut_lt K _ _ _ (Nat.zero_lt_succ _)]
    exact TuranAll.core_base K O h1 h10 r0 (ρ 0) (K.add K.one (K.neg (ρ 0))) (to_sub K O _ _ (hρ1 0)) (hρ 0) (by lib_ring) h0
  · intro m
    cases Nat.lt_or_ge (m + 1) (N + 1) with
    | inl h =>
      rw [cut_lt K _ _ _ h, cut_lt K _ _ _ (Nat.lt_succ_of_lt h), cut_lt K _ _ _ (Nat.lt_of_succ_lt h)]
      exact core_flat K O h1 h10 (m + 1) _ _ _ (hρ _) (hρ1 _) (hm m) (sz (m + 1))
    | inr h =>
      rw [cut_ge K (N + 1) ρ (m + 1) h]
      cases Nat.lt_or_ge (m + 1) (N + 2) with
      | inl h2 =>
        have e : m = N := eq_of_le _ _ (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ h2)) (Nat.le_of_succ_le_succ h)
        subst e
        rw [cut_lt K _ _ _ h2, cut_lt K _ _ _ (Nat.lt_succ_self m)]
        have g := HeatCut.core_end K O h1 h10 j _ _ (hρ1 m) hl
        rw [show j + 2 = m + 1 from congrArg (fun t => t + 1) hj.symm] at g
        exact g
      | inr h2 =>
        rw [cut_ge K _ _ _ h2, cut_ge K _ _ _ (Nat.le_of_succ_le_succ h2)]
        exact core_out K O h1 _ _ (SU2CharExp.cN_nn K O h1 _)


/-- the same for two slopes -/
theorem two_end (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (r0 a b : R) (L N j : Nat) (hj : N = j + 1)
    (hr0 : O.le K.zero r0) (hrn : r0 ≠ K.zero) (ha : O.le K.zero a) (han : a ≠ K.zero) (hbn : b ≠ K.zero)
    (hab : O.le a b) (hb1 : O.le b K.one) (h0 : O.le (K.mul r0 r0) (pwR K a 3))
    (hl : O.le (K.add (K.mul (rs K r0 (step a b L) (N + 1)) (rs K r0 (step a b L) (N + 1))) (K.mul (rs K r0 (step a b L) (N + 1)) (rs K r0 (step a b L) (N + 1)))) (K.add K.one (K.neg b))) (hLN : L ≤ N) :
    L1Full.Good K O (refL K r0 (step a b L) N) := by
  have hb := O.le_trans _ _ _ ha hab
  have top : ∀ L k, L ≤ k → step a b L k = b := by
    intro L
    induction L with
    | zero => intro k _; rfl
    | succ L ih =>
      intro k h
      cases k with
      | zero => exact absurd h (Nat.not_succ_le_zero _)
      | succ k => exact ih k (Nat.le_of_succ_le_succ h)
  refine mono_end K O F h1 h10 r0 (step a b L) N j hj hr0 hrn ?_ ?_ ?_ (step_mono K O a b hab L) ?_ ?_
  · intro k
    cases step_or a b L k with
    | inl e => rw [e]; exact ha
    | inr e => rw [e]; exact hb
  · intro k
    cases step_or a b L k with
    | inl e => rw [e]; exact han
    | inr e => rw [e]; exact hbn
  · intro k
    cases step_or a b L k with
    | inl e => rw [e]; exact O.le_trans _ _ _ hab hb1
    | inr e => rw [e]; exact hb1
  · cases step_or a b L 0 with
    | inl e => rw [e]; exact h0
    | inr e => rw [e]; exact O.le_trans _ _ _ h0 (TuranAll.pw_mono K O h1 a b ha hab 3)
  · rw [top L N hLN]; exact hl


theorem rs_drop (h1 : O.le K.zero K.one) (r0 : R) (ρ : Nat → R) (b : R) (h0 : O.le K.zero r0) (h01 : O.le r0 K.one) (hρ : ∀ k, O.le K.zero (ρ k))
    (hb : O.le K.zero b) (hb1 : O.le b K.one) (hρb : ∀ k, O.le (ρ k) b) (k : Nat) : ∀ i, O.le (rs K r0 ρ (k + i)) (pwR K b i)
  | 0 => rs_le K O h1 r0 ρ h01 hρ (fun k => O.le_trans _ _ _ (hρb k) hb1) k
  | i + 1 => by
    have ih := rs_drop h1 r0 ρ b h0 h01 hρ hb hb1 hρb k i
    refine O.le_trans _ _ _ (MKDecFlow.mul_mono K O _ _ _ _ (hρ (k + i)) (ThetaDup5.pw_nn K O b hb h1 i) (hρb (k + i)) ih) (R2aAbs.leq K O _ _ ?_)
    show K.mul b (pwR K b i) = K.mul (pwR K b i) b
    lib_ring

/-- **v-good by the last ratio** -/
theorem t_end (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (β e : R) (M : Nat) (hβ : YMChain.Pos K O β) (hβ1 : O.le β K.one)
    (hE : O.le (pwR K (K.mul β β) (4 * M)) e) (hE2 : O.le (K.add (K.mul e e) (K.mul e e)) (K.add K.one (K.neg (K.mul β β))))
    (s : Nat) (hs : 1 ≤ s) (b : R) (hb : b = pwR K (K.mul β β) s) (p : R) (hp : YMChain.Pos K O p) (hpb : O.le (K.mul p p) b)
    (L N M' : Nat) (hN : N + 1 = L + M') (hM : 1 ≤ M') (hN1 : 1 ≤ N) (hMM : 4 * M ≤ s * M') :
    L1Full.Good K O (MKDecFlow.T K b L p N) ∧ FlowStep.ANoninc K O (MKDecFlow.T K b L p N) := by
  have bb := B2Box.pos_mul K O _ _ hβ hβ
  have bb1 := MKDecFlow.mul_le_one K O h1 _ _ hβ.1 hβ1 hβ1
  have b0 : YMChain.Pos K O b := by rw [hb]; exact VLrSeq.pos_pwR K O h1 h10 _ bb s
  have b1 : O.le b K.one := by rw [hb]; exact Tail.pw_le_one K O h1 _ bb.1 bb1 s
  have bB : O.le b (K.mul β β) := by
    have t := ConeBound.pw_anti K O h1 _ bb.1 bb1 s 1 hs
    rw [← hb] at t
    exact O.le_trans _ _ _ t (R2aAbs.leq K O _ _ (by show K.mul K.one (K.mul β β) = K.mul β β; lib_ring))
  have pp := B2Box.pos_mul K O _ _ hp hp
  have r0 := B2Box.pos_mul K O _ _ pp hp
  have p1 : O.le p K.one := by
    cases O.le_total p K.one with
    | inl a => exact a
    | inr a =>
      have t := O.mul_le_mul_right _ _ _ a hp.1
      rw [K.one_mul] at t
      exact O.le_trans _ _ _ t (O.le_trans _ _ _ hpb b1)
  have pp1 := O.le_trans _ _ _ hpb b1
  have r1 := MKDecFlow.mul_le_one K O h1 _ _ pp.1 pp1 p1
  have s0 : ∀ k, O.le K.zero (step (K.mul p p) b L k) := fun k => by
    cases step_or (K.mul p p) b L k with
    | inl e => rw [e]; exact pp.1
    | inr e => rw [e]; exact b0.1
  have sb : ∀ k, O.le (step (K.mul p p) b L k) b := fun k => by
    cases step_or (K.mul p p) b L k with
    | inl e => rw [e]; exact hpb
    | inr e => rw [e]; exact O.le_refl _
  have hLN : L ≤ N := by
    obtain ⟨d, hd⟩ := VQChunk.le_ex hM
    have t : N + 1 = L + d + 1 := by rw [hN, hd]; lib_nat
    rw [Nat.succ.inj t]
    exact Nat.le_add_right _ _
  constructor
  · cases N with
    | zero => exact absurd hN1 (Nat.not_succ_le_zero 0)
    | succ j =>
      refine two_end K O F h1 h10 _ _ b L (j + 1) j rfl r0.1 r0.2 pp.1 pp.2 b0.2 hpb b1 ?_ ?_ hLN
      · refine R2aAbs.leq K O _ _ ?_
        show _ = K.mul (K.mul (K.mul K.one (K.mul p p)) (K.mul p p)) (K.mul p p)
        lib_ring
      · have d := rs_drop K O h1 (K.mul (K.mul p p) p) (step (K.mul p p) b L) b r0.1 r1 s0 b0.1 b1 sb L M'
        rw [← hN, hb, WindowLin.pw_pw, ← hb] at d
        have d2 := O.le_trans _ _ _ d (O.le_trans _ _ _ (ConeBound.pw_anti K O h1 _ bb.1 bb1 _ _ hMM) hE)
        have rn := rs_nn K O (K.mul (K.mul p p) p) (step (K.mul p p) b L) r0.1 s0 (j + 1 + 1)
        have q := MKDecFlow.mul_mono K O _ _ _ _ rn (O.le_trans _ _ _ rn d2) d2 d2
        have z := UVRec.to_sub K O _ _ q
        refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ z z)
          (UVRec.nn_add K O _ _ (UVRec.to_sub K O _ _ hE2) (UVRec.to_sub K O _ _ bB))) ?_
        generalize rs K (K.mul (K.mul p p) p) (step (K.mul p p) b L) (j + 1 + 1) = x
        lib_ring
  · exact mono_anon K O h1 _ _ N r0.1 r1 s0 (fun k => O.le_trans _ _ _ (sb k) b1)

end EndGood

#print axioms EndGood.mono_end
#print axioms EndGood.two_end
#print axioms EndGood.rs_drop
#print axioms EndGood.t_end

/-
  ym/RungB — T45, G78g route (B): one rung of the ladder against a reference whose tail ratios z satisfy the
  VV equality. Tail part: the ratio sequence of the v-good list Y = mk Mr (RatioSeq) is compared with z by forward
  shooting (TailShoot.tail_cmp, indices shifted by N, end N + T). Lean 4 core only, no axioms.
-/
import ym.RatioSeq
import ym.HeatStepMK
import ym.FlowIter
import ym.FlowRC
import ym.FlowRatio

namespace RungB

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- ratios of a v-good list are nonzero before the end -/
theorem yr_ne (h10 : K.one ≠ K.zero) (Y : List R) (hg : L1Full.Good K O Y) (n : Nat) (hn : n + 1 < Y.length) :
    RatioSeq.yr K O F Y n ≠ K.zero := fun e => by
  unfold RatioSeq.yr at e
  have nz := hg.2.1 n (Nat.lt_trans (Nat.lt_succ_self n) hn)
  have ip := F.inv_pos _ (hg.1 n) nz
  have inz : F.inv (co K Y n) ≠ K.zero := fun e' => h10 (by
    have := F.mul_inv _ nz
    rw [e'] at this
    rw [← this]; lib_ring)
  rw [K.mul_comm] at e
  exact hg.2.1 (n + 1) hn (O.pos_mul_eq_zero _ _ ip inz e)

theorem mul_ne (a b : R) (ha : O.le K.zero a) (hane : a ≠ K.zero) (hbne : b ≠ K.zero) : K.mul a b ≠ K.zero :=
  fun e => hbne (O.pos_mul_eq_zero _ _ ha hane e)

/-- **tail comparison for a v-good list against a VV-equality ratio sequence** (from N to N + T) -/
theorem tail_vs_ref (h10 : K.one ≠ K.zero) (Y : List R) (hg : L1Full.Good K O Y) (N T : Nat)
    (hL : Y.length = N + T + 1) (z : Nat → R)
    (hz0 : ∀ k, O.le K.zero (z (N + k))) (hzne : ∀ k, k < T → z (N + k) ≠ K.zero)
    (hzd : ∀ k, k + 1 ≤ T → O.le (z (N + (k + 1))) (z (N + k)))
    (hZ : ∀ k, k + 2 ≤ T → K.mul (z (N + (k + 1))) (K.add K.one (K.mul (z (N + k)) (z (N + (k + 1)))))
      = K.mul (z (N + k)) (K.add K.one (K.mul (z (N + (k + 1))) (z (N + (k + 2))))))
    (hzE : z (N + T) = K.zero) (hN : O.le (RatioSeq.yr K O F Y N) (z N)) :
    ∀ i, i ≤ T → O.le (RatioSeq.yr K O F Y (N + i)) (z (N + i)) := by
  have lt1 : ∀ k, k < T → N + k + 1 < Y.length := fun k hk => by
    rw [hL]; exact Nat.succ_lt_succ (Nat.add_lt_add_left hk N)
  have r := TailShoot.tail_cmp K O (fun k => RatioSeq.yr K O F Y (N + k)) (fun k => z (N + k)) 0 T
    (fun k => RatioSeq.yr_nn K O F Y hg (N + k)) hz0 (fun k => RatioSeq.yr_dec K O F Y hg (N + k)) hzd
    (fun k hk => by
      have k0 : k < T := Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self k)) hk
      have k1 : k + 1 < T := hk
      have y0 := yr_ne K O F h10 Y hg (N + k) (lt1 k k0)
      have y1 := yr_ne K O F h10 Y hg (N + (k + 1)) (lt1 (k + 1) k1)
      exact mul_ne K O _ _ (O.mul_nonneg _ _ (RatioSeq.yr_nn K O F Y hg _) (RatioSeq.yr_nn K O F Y hg _))
        (mul_ne K O _ _ (RatioSeq.yr_nn K O F Y hg _) y0 y1)
        (mul_ne K O _ _ (hz0 k) (hzne k k0) (hzne (k + 1) k1)))
    (fun k hk => RatioSeq.yr_vv K O F Y hg (N + k) (by rw [hL]; exact Nat.succ_lt_succ (Nat.add_lt_add_left hk N)))
    hZ hN (by
      show O.le (RatioSeq.yr K O F Y (N + T)) (z (N + T))
      rw [hzE]; unfold RatioSeq.yr
      rw [HeatLR.co_out K Y (N + T + 1) (by rw [hL]; exact Nat.le_refl _)]
      exact TripleE.le_of_eq' K O _ _ (by lib_ring))
  intro i hi
  have := r i (by rw [Nat.zero_add]; exact hi)
  rw [Nat.zero_add] at this
  exact this

/-- **ratio bound ⇒ cross inequality** against a reference with M′_{n+1} = z·M′_n (Y v-good) -/
theorem cross_tail (Y M' : List R) (hg : L1Full.Good K O Y) (n : Nat) (z : R) (hM0 : O.le K.zero (co K M' n))
    (hM : co K M' (n + 1) = K.mul z (co K M' n)) (hle : O.le (RatioSeq.yr K O F Y n) z) :
    O.le (K.mul (co K Y (n + 1)) (co K M' n)) (K.mul (co K Y n) (co K M' (n + 1))) := by
  rw [hM]
  cases Nat.lt_or_ge n Y.length with
  | inr h =>
    rw [HeatLR.co_out K Y (n + 1) (Nat.le_succ_of_le h), HeatLR.co_out K Y n h]
    exact TripleE.le_of_eq' K O _ _ (by lib_ring)
  | inl h =>
    have nz := hg.2.1 n h
    have e : co K Y (n + 1) = K.mul (RatioSeq.yr K O F Y n) (co K Y n) := by
      unfold RatioSeq.yr
      calc co K Y (n + 1) = K.mul (co K Y (n + 1)) (K.mul (co K Y n) (F.inv (co K Y n))) := by
            rw [F.mul_inv _ nz]; lib_ring
        _ = _ := by lib_ring
    rw [e]
    have w := O.mul_le_mul_right _ _ (K.mul (co K Y n) (co K M' n)) hle (O.mul_nonneg _ _ (hg.1 n) hM0)
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **one rung of route (B)**: X ≼ Mr (Mr v-good, a nonincreasing) and a v-good reference M′ (same length as mk Mr)
  with head cross inequalities n < N and tail ratios z (VV equality, z_{N+T} = 0) dominating the flow ratio at N
  give mk X ≼ M′ -/
theorem rung_B (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mr M' : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hMg : L1Full.Good K O Mr) (haM : FlowStep.ANoninc K O Mr)
    (hX : X.length = M + 2) (hM : Mr.length = M + 2) (hb : FlowCmp.Below K O X Mr)
    (hM'g : L1Full.Good K O M') (N T : Nat) (hNT : 4 * M + 5 = N + T + 1) (hM'l : M'.length = 4 * M + 5)
    (hhead : ∀ n, n < N → O.le (K.mul (co K (FlowStep.mk K O F Mr M) (n + 1)) (co K M' n))
      (K.mul (co K (FlowStep.mk K O F Mr M) n) (co K M' (n + 1))))
    (z : Nat → R) (hz : ∀ n, N ≤ n → co K M' (n + 1) = K.mul (z n) (co K M' n))
    (hz0 : ∀ k, O.le K.zero (z (N + k))) (hzne : ∀ k, k < T → z (N + k) ≠ K.zero)
    (hzd : ∀ k, k + 1 ≤ T → O.le (z (N + (k + 1))) (z (N + k)))
    (hZ : ∀ k, k + 2 ≤ T → K.mul (z (N + (k + 1))) (K.add K.one (K.mul (z (N + k)) (z (N + (k + 1)))))
      = K.mul (z (N + k)) (K.add K.one (K.mul (z (N + (k + 1))) (z (N + (k + 2))))))
    (hzE : z (N + T) = K.zero) (hN : O.le (RatioSeq.yr K O F (FlowStep.mk K O F Mr M) N) (z N)) :
    FlowCmp.Below K O (FlowStep.mk K O F X M) M' := by
  have fs := FlowStep.flow_step K O F h1 h10 Mr hMg M hM haM
  have hl : (FlowStep.mk K O F Mr M).length = N + T + 1 := by rw [FlowStep.len_mk]; exact hNT
  have tl := tail_vs_ref K O F h10 (FlowStep.mk K O F Mr M) fs.1 N T hl z hz0 hzne hzd hZ hzE hN
  have lr : ∀ n, O.le (K.mul (co K (FlowStep.mk K O F Mr M) (n + 1)) (co K M' n))
      (K.mul (co K (FlowStep.mk K O F Mr M) n) (co K M' (n + 1))) := fun n => by
    cases Nat.lt_or_ge n N with
    | inl h => exact hhead n h
    | inr h =>
      obtain ⟨i, hi⟩ := Nat.le.dest h
      cases Nat.lt_or_ge T i with
      | inl hTi =>
        -- beyond the end: Y_{n+1} = 0
        have hout : (FlowStep.mk K O F Mr M).length ≤ n + 1 := by
          rw [hl, ← hi]; exact Nat.succ_le_succ (Nat.le_of_lt (Nat.add_lt_add_left hTi N))
        rw [HeatLR.co_out K _ (n + 1) hout]
        exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring))
          (O.mul_nonneg _ _ (fs.1.1 n) (hM'g.1 (n + 1)))
      | inr hiT =>
        rw [← hi]
        exact cross_tail K O F _ M' fs.1 (N + i) (z (N + i)) (hM'g.1 _) (hz (N + i) (Nat.le_add_right N i)) (tl i hiT)
  have b2 := FlowCmp.ratio_formB K O F _ M' (4 * M + 5) (FlowStep.len_mk K O F Mr M) hM'l hM'g fs.1.1 lr
  exact HeatStepMK.below_trans K O _ _ _ (FlowCmp.mk_cmp K O F h1 h10 X Mr hXg hMg M hX hM haM hb) b2

/-- **the ladder**: if every rung carries "below Ref k" to "below Ref (k+1)" after one MK step (rung_B), then every
  flow iterate lies below its reference -/
theorem ladder_B (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X) (hX : X.length = M + 2) (Ref : Nat → List R)
    (hrung : ∀ k (Y : List R), L1Full.Good K O Y → Y.length = FlowIter.itM M k + 2 → FlowCmp.Below K O Y (Ref k) →
      FlowCmp.Below K O (FlowStep.mk K O F Y (FlowIter.itM M k)) (Ref (k + 1)))
    (hb0 : FlowCmp.Below K O X (Ref 0)) :
    ∀ k, FlowCmp.Below K O (FlowIter.itX K O F X M k) (Ref k) ∧ L1Full.Good K O (FlowIter.itX K O F X M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F X M k) ∧ (FlowIter.itX K O F X M k).length = FlowIter.itM M k + 2
  | 0 => ⟨hb0, hXg, hXa, hX⟩
  | k + 1 => by
    have ⟨hb, hg, ha, hl⟩ := ladder_B h1 h10 X M hXg hXa hX Ref hrung hb0 k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    exact ⟨hrung k _ hg hl hb, fs.1, fs.2, FlowStep.len_mk K O F _ _⟩

/-- **the end of the ladder**: at the last rung K the reference has ratio class σ₀; from there the flow stays in the
  ratio class along any majorant σ_{j+1} ≥ (4σ_j)⁴ (FlowRC.below_RC, FlowRatio.flow_ratio) -/
theorem ladder_end (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (hXa : FlowStep.ANoninc K O X) (hX : X.length = M + 2) (Ref : Nat → List R)
    (hrung : ∀ k (Y : List R), L1Full.Good K O Y → Y.length = FlowIter.itM M k + 2 → FlowCmp.Below K O Y (Ref k) →
      FlowCmp.Below K O (FlowStep.mk K O F Y (FlowIter.itM M k)) (Ref (k + 1)))
    (hb0 : FlowCmp.Below K O X (Ref 0)) (Kend : Nat) (σ : Nat → R) (hσ : ∀ i, O.le K.zero (σ i))
    (hstep : ∀ i, O.le (pwR K (K.add (K.add (σ i) (σ i)) (K.add (σ i) (σ i))) 4) (σ (i + 1)))
    (hR : RatioStep.RC K O (σ 0) (Ref Kend)) :
    ∀ j, RatioStep.RC K O (σ j) (FlowIter.itX K O F (FlowIter.itX K O F X M Kend) (FlowIter.itM M Kend) j) := by
  have L := ladder_B K O F h1 h10 X M hXg hXa hX Ref hrung hb0 Kend
  have r0 := FlowRC.below_RC K O (σ 0) (hσ 0) _ _ L.1 hR
  intro j
  exact (FlowRatio.flow_ratio K O F h1 h10 _ _ L.2.1 L.2.2.1 L.2.2.2 σ hσ hstep r0 j).2.2.2

/-- **a v-good list below a VV-equality reference** (same length N + T + 1): head cross inequalities for n < N,
  tail ratios z (VV equality, z_{N+T} = 0) dominating the list ratio at N give Y ≼ M′ (used for the Wilson start and
  inside every rung) -/
theorem below_of_ref (h10 : K.one ≠ K.zero) (Y M' : List R) (hg : L1Full.Good K O Y) (hM'g : L1Full.Good K O M')
    (N T : Nat) (hYl : Y.length = N + T + 1) (hM'l : M'.length = N + T + 1)
    (hhead : ∀ n, n < N → O.le (K.mul (co K Y (n + 1)) (co K M' n)) (K.mul (co K Y n) (co K M' (n + 1))))
    (z : Nat → R) (hz : ∀ n, N ≤ n → co K M' (n + 1) = K.mul (z n) (co K M' n))
    (hz0 : ∀ k, O.le K.zero (z (N + k))) (hzne : ∀ k, k < T → z (N + k) ≠ K.zero)
    (hzd : ∀ k, k + 1 ≤ T → O.le (z (N + (k + 1))) (z (N + k)))
    (hZ : ∀ k, k + 2 ≤ T → K.mul (z (N + (k + 1))) (K.add K.one (K.mul (z (N + k)) (z (N + (k + 1)))))
      = K.mul (z (N + k)) (K.add K.one (K.mul (z (N + (k + 1))) (z (N + (k + 2))))))
    (hzE : z (N + T) = K.zero) (hN : O.le (RatioSeq.yr K O F Y N) (z N)) :
    FlowCmp.Below K O Y M' := by
  have tl := tail_vs_ref K O F h10 Y hg N T hYl z hz0 hzne hzd hZ hzE hN
  have lr : ∀ n, O.le (K.mul (co K Y (n + 1)) (co K M' n)) (K.mul (co K Y n) (co K M' (n + 1))) := fun n => by
    cases Nat.lt_or_ge n N with
    | inl h => exact hhead n h
    | inr h =>
      obtain ⟨i, hi⟩ := Nat.le.dest h
      cases Nat.lt_or_ge T i with
      | inl hTi =>
        have hout : Y.length ≤ n + 1 := by
          rw [hYl, ← hi]; exact Nat.succ_le_succ (Nat.le_of_lt (Nat.add_lt_add_left hTi N))
        rw [HeatLR.co_out K _ (n + 1) hout]
        exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.mul_nonneg _ _ (hg.1 n) (hM'g.1 (n + 1)))
      | inr hiT =>
        rw [← hi]
        exact cross_tail K O F _ M' hg (N + i) (z (N + i)) (hM'g.1 _) (hz (N + i) (Nat.le_add_right N i)) (tl i hiT)
  exact FlowCmp.ratio_formB K O F _ M' (N + T + 1) hYl hM'l hM'g hg.1 lr

end RungB

#print axioms RungB.yr_ne
#print axioms RungB.mul_ne
#print axioms RungB.tail_vs_ref
#print axioms RungB.cross_tail
#print axioms RungB.rung_B
#print axioms RungB.ladder_B
#print axioms RungB.ladder_end
#print axioms RungB.below_of_ref

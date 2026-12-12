/-
  ym/FlowRatio — T45, G73 route (1): the uniform ratio class along the unnormalised MK flow of FlowStep.
    RC σ X (x_{n+1} <= σ x_n), x_0 ≠ 0  ⇒  RC (2σ) (X·X)                         (prod_RC; by scaling to 1 :: a and
                                                                                 RatioStep.nprod_ratio)
    RC σ X, X v-good ⇒ RC ((4σ)^4) (mk X)                                        (mk_RC)
  and along the flow with any majorant sequence σ_{k+1} >= (4σ_k)^4 (flow_ratio).
  Lean 4 core only, no axioms.
-/
import ym.FlowIter
import ym.RatioStep
import ym.ProjMK

namespace FlowRatio

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem co_scale (c : R) : ∀ (l : List R) (k : Nat), co K (Projective.scaleL K c l) k = K.mul c (co K l k)
  | [], _ => by show K.zero = K.mul c K.zero; lib_ring
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => co_scale c l k

theorem scale_one : ∀ (l : List R), Projective.scaleL K K.one l = l
  | [] => rfl
  | x :: l => by
    show K.mul K.one x :: Projective.scaleL K K.one l = x :: l
    rw [scale_one l, K.one_mul]

include F

/-- **product keeps a ratio bound, doubled** -/
theorem prod_RC (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (σ : R) (hσ : O.le K.zero σ) (X : List R) (M : Nat)
    (hX : X.length = M + 2) (hX0 : co K X 0 ≠ K.zero) (hc : RatioStep.RC K O σ X) :
    RatioStep.RC K O (K.add σ σ) (L1Full.prodL K X M) := by
  cases X with
  | nil => exact Nat.noConfusion hX
  | cons s Y =>
    have s0 : O.le K.zero s := hc.1 0
    have sne : s ≠ K.zero := hX0
    have i0 := F.inv_pos _ s0 sne
    have si : K.mul s (F.inv s) = K.one := F.mul_inv _ sne
    -- the normalised list 1 :: a
    have ha : ∀ k, co K (K.one :: Projective.scaleL K (F.inv s) Y) k = K.mul (F.inv s) (co K (s :: Y) k) := by
      intro k
      cases k with
      | zero => show K.one = K.mul (F.inv s) s; rw [K.mul_comm]; exact si.symm
      | succ k => exact co_scale K (F.inv s) Y k
    have hXs : s :: Y = Projective.scaleL K s (K.one :: Projective.scaleL K (F.inv s) Y) := by
      show s :: Y = K.mul s K.one :: Projective.scaleL K s (Projective.scaleL K (F.inv s) Y)
      rw [ProjMK.scale_scaleL K s (F.inv s) Y, si, scale_one, show K.mul s K.one = s by lib_ring]
    have hRC : RatioStep.RC K O σ (K.one :: Projective.scaleL K (F.inv s) Y) := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · rw [ha]; exact O.mul_nonneg _ _ i0 (hc.1 k)
      · rw [ha, ha]
        have t := O.mul_le_mul_right _ _ (F.inv s) (hc.2 k) i0
        refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ t (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
    let a := Projective.scaleL K (F.inv s) Y
    have hann : ∀ x, memL x a → O.le K.zero x := fun x hx => RatioStep.mem_nn K O _ hRC.1 x (Or.inr hx)
    have c0 := MigdalCone.c0_ge_one K O h1 a a hann hann
    have c0n : O.le K.zero (cgc K (K.one :: a) (K.one :: a) 0) := O.le_trans _ _ _ h1 c0
    have c0ne : cgc K (K.one :: a) (K.one :: a) 0 ≠ K.zero := fun e => by
      rw [e] at c0; exact h10 (O.le_antisymm _ _ c0 h1)
    have ci := F.mul_inv _ c0ne
    have P := RatioStep.nprod_ratio K O F h1 h10 σ hσ a hRC (2 * M + 4)
    have coP : ∀ k, k < 2 * M + 4 → co K (MigdalCone.nprod K O F (K.one :: a) (K.one :: a) (2 * M + 4)) k
        = K.mul (cgc K (K.one :: a) (K.one :: a) k) (F.inv (cgc K (K.one :: a) (K.one :: a) 0)) := fun k hk => by
      unfold MigdalCone.nprod
      rw [RatioStep.co_lmap K _ (2 * M + 4) 0 k hk, Nat.zero_add]
    have cX : ∀ k, cgc K (s :: Y) (s :: Y) k = K.mul (K.mul s s) (cgc K (K.one :: a) (K.one :: a) k) := fun k => by
      rw [hXs]; exact Projective.cgc_scale K s s _ _ k
    have coZ := L1Full.co_prodL K (s :: Y) M hX
    have Znn : ∀ k, O.le K.zero (cgc K (s :: Y) (s :: Y) k) := fun k =>
      HeatL1All.cgc_nn K O _ _ (M + 1) hX hc.1 hc.1 k
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [coZ]; exact Znn k
    · rw [coZ, coZ]
      cases Nat.lt_or_ge (k + 1) (2 * M + 4) with
      | inl hk =>
        have t := P.2 k
        rw [coP (k + 1) hk, coP k (Nat.lt_of_succ_lt hk)] at t
        have w := O.mul_le_mul_right _ _ (K.mul (K.mul s s) (cgc K (K.one :: a) (K.one :: a) 0)) t
          (O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 s0) c0n)
        rw [cX, cX]
        refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
        · have r : K.mul (K.mul (cgc K (K.one :: a) (K.one :: a) (k + 1)) (F.inv (cgc K (K.one :: a) (K.one :: a) 0)))
              (K.mul (K.mul s s) (cgc K (K.one :: a) (K.one :: a) 0))
              = K.mul (K.mul (K.mul s s) (cgc K (K.one :: a) (K.one :: a) (k + 1)))
                  (K.mul (cgc K (K.one :: a) (K.one :: a) 0) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) := by lib_ring
          rw [r, ci]; lib_ring
        · have r : K.mul (K.mul (K.add σ σ) (K.mul (cgc K (K.one :: a) (K.one :: a) k) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))))
              (K.mul (K.mul s s) (cgc K (K.one :: a) (K.one :: a) 0))
              = K.mul (K.mul (K.add σ σ) (K.mul (K.mul s s) (cgc K (K.one :: a) (K.one :: a) k)))
                  (K.mul (cgc K (K.one :: a) (K.one :: a) 0) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) := by lib_ring
          rw [r, ci]; lib_ring
      | inr hk =>
        rw [L1Full.cgc_far K (s :: Y) M hX (k + 1) (Nat.le_of_succ_le hk)]
        have hs2 : O.le K.zero (K.add σ σ) := by
          have := O.add_le_add _ _ _ _ hσ hσ; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
        exact O.mul_nonneg _ _ hs2 (Znn k)

/-- **one MK step**: ratio σ for a v-good X gives ratio (4σ)⁴ -/
theorem mk_RC (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (σ : R) (hσ : O.le K.zero σ) (X : List R) (M : Nat)
    (hX : X.length = M + 2) (hXg : L1Full.Good K O X) (hc : RatioStep.RC K O σ X) :
    RatioStep.RC K O (pwR K (K.add (K.add σ σ) (K.add σ σ)) 4) (FlowStep.mk K O F X M) := by
  have hX0 : co K X 0 ≠ K.zero := hXg.2.1 0 (by rw [hX]; exact Nat.zero_lt_succ _)
  have Z := prod_RC K O F h1 h10 σ hσ X M hX hX0 hc
  have hZl : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have hZg := L1Full.Good_prod K O X hXg M hX F
  have hZ0 : co K (L1Full.prodL K X M) 0 ≠ K.zero := hZg.2.1 0 (by rw [hZl]; exact Nat.zero_lt_succ _)
  have h2 : O.le K.zero (K.add σ σ) := by
    have := O.add_le_add _ _ _ _ hσ hσ; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have Y := prod_RC K O F h1 h10 _ h2 _ (2 * M + 1) hZl hZ0 Z
  have h4 : O.le K.zero (K.add (K.add σ σ) (K.add σ σ)) := by
    have := O.add_le_add _ _ _ _ h2 h2; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  exact RatioStep.decM_ratio K O F h1 h10 _ h4 _ Y

/-- **along the flow**: a majorant σ_{k+1} >= (4σ_k)^4 bounds the ratios of every step -/
theorem flow_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (M : Nat)
    (hXg : L1Full.Good K O X) (ha : FlowStep.ANoninc K O X) (hX : X.length = M + 2)
    (σ : Nat → R) (hσ : ∀ i, O.le K.zero (σ i))
    (hstep : ∀ i, O.le (pwR K (K.add (K.add (σ i) (σ i)) (K.add (σ i) (σ i))) 4) (σ (i + 1)))
    (h0 : RatioStep.RC K O (σ 0) X) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F X M k) ∧ FlowStep.ANoninc K O (FlowIter.itX K O F X M k) ∧
      (FlowIter.itX K O F X M k).length = FlowIter.itM M k + 2 ∧ RatioStep.RC K O (σ k) (FlowIter.itX K O F X M k)
  | 0 => ⟨hXg, ha, hX, h0⟩
  | k + 1 => by
    have ⟨g, a, l, r⟩ := flow_ratio h1 h10 X M hXg ha hX σ hσ hstep h0 k
    have fs := FlowStep.flow_step K O F h1 h10 _ g _ l a
    exact ⟨fs.1, fs.2, FlowStep.len_mk K O F _ _,
      RatioStep.RC_mono K O _ _ (hstep k) _ (mk_RC K O F h1 h10 (σ k) (hσ k) _ _ l g r)⟩

end FlowRatio

#print axioms FlowRatio.co_scale
#print axioms FlowRatio.scale_one
#print axioms FlowRatio.prod_RC
#print axioms FlowRatio.mk_RC
#print axioms FlowRatio.flow_ratio

/-
  ym/WilsonCone4 — T45, G74 (small-β leg): for 0 < t ≤ 1 with t ≤ h³ (h + h = 1, so t ≤ 1/8, β ≤ 1/4) the
  unnormalised Wilson MK flow X_k (FlowStep.mk iterates from wl(t, Kk, M+2)) is, from step 4 on and at every
  later step, in the ratio class RC h⁸⁸, and its normalisation X_k / X_k(0) lies in the strong-coupling cone
  ConeBound.Bd h⁸ — for every truncation Kk and every starting length; v-goodness and a nonincreasing hold at
  every step as well. Ingredients: WilsonRC.wl_RC, WilsonFlow.wilson_flow, FlowRatio.flow_ratio with the
  RatioStep.sigG schedule, RatioStep.RC_bd. Lean 4 core only, no axioms.
-/
import ym.WilsonRC

namespace WilsonCone4

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- RC is invariant under nonnegative scaling -/
theorem RC_scale (σ c : R) (hc : O.le K.zero c) (l : List R) (h : RatioStep.RC K O σ l) :
    RatioStep.RC K O σ (Projective.scaleL K c l) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [FlowRatio.co_scale K c l k]; exact O.mul_nonneg _ _ hc (h.1 k)
  · rw [FlowRatio.co_scale K c l (k + 1), FlowRatio.co_scale K c l k]
    have w := O.mul_le_mul_right _ _ c (h.2 k) hc
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

/-- a list in RC σ with σ ≤ r⁴, normalised by its head, lies in the cone Bd r -/
theorem norm_bd (h1 : O.le K.zero K.one) (σ r : R) (hσ : O.le K.zero σ) (hr : O.le K.zero r)
    (hsr : O.le σ (pwR K r 4)) (x0 : R) (Y : List R) (hx0 : x0 ≠ K.zero) (h : RatioStep.RC K O σ (x0 :: Y)) :
    ConeBound.Bd K O r 0 (Projective.scaleL K (F.inv x0) (x0 :: Y)) := by
  have hx : O.le K.zero x0 := h.1 0
  have hs := RC_scale K O σ (F.inv x0) (F.inv_pos _ hx hx0) _ h
  have e1 : K.mul (F.inv x0) x0 = K.one := by rw [K.mul_comm]; exact F.mul_inv x0 hx0
  show ConeBound.Bd K O r 0 (K.mul (F.inv x0) x0 :: List.map (K.mul (F.inv x0)) Y)
  change RatioStep.RC K O σ (K.mul (F.inv x0) x0 :: List.map (K.mul (F.inv x0)) Y) at hs
  rw [e1] at hs ⊢
  exact RatioStep.RC_bd K O h1 σ r hσ hr hsr _ hs

/-- **the Wilson MK flow enters the strong-coupling cone after 4 steps and stays** (t ≤ h³, t ≤ 1, t ≠ 0) -/
theorem wilson_cone4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one)
    (h0 : O.le K.zero h) (t : R) (ht0 : O.le K.zero t) (ht1 : O.le t K.one) (htne : t ≠ K.zero)
    (hs : O.le t (pwR K h 3)) (Kk M : Nat) (k : Nat) :
    L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4)) ∧
      RatioStep.RC K O (pwR K h 88) (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4)) ∧
      ConeBound.Bd K O (pwR K h 8) 0 (Projective.scaleL K
        (F.inv (co K (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4)) 0))
        (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4))) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [show K.add h K.zero = h by lib_ring, hh] at this; exact this
  have pn := AreaLower.pw_nn K O h h0 h1
  have sn : ∀ i, O.le K.zero (RatioStep.sigG K t h i) := fun i => by
    match i with
    | 0 => exact ht0
    | 1 => exact pn 4
    | 2 => exact pn 8
    | 3 => exact pn 24
    | _ + 4 => exact pn 88
  have st : ∀ i, O.le (pwR K (K.add (K.add (RatioStep.sigG K t h i) (RatioStep.sigG K t h i))
      (K.add (RatioStep.sigG K t h i) (RatioStep.sigG K t h i))) 4) (RatioStep.sigG K t h (i + 1)) := by
    intro i
    match i with
    | 0 => exact RatioStep.four_pow K O h1 h hh h0 _ (sn 0) 1 hs
    | 1 => exact RatioStep.four_pow K O h1 h hh h0 _ (sn 1) 2 (O.le_refl _)
    | 2 => exact RatioStep.four_pow K O h1 h hh h0 _ (sn 2) 6 (O.le_refl _)
    | 3 => exact RatioStep.four_pow K O h1 h hh h0 _ (sn 3) 22 (O.le_refl _)
    | i + 4 => exact O.le_trans _ _ _ (RatioStep.four_pow K O h1 h hh h0 _ (sn (i + 4)) 86 (O.le_refl _)) (by show O.le (pwR K h (4 * 86)) (pwR K h 88); rw [show 4 * 86 = 88 + 256 from rfl]; exact SmallQ.pw_anti K O h1 h h0 hle 88 256)
  have s0 := WilsonFlow.wilson_flow K O F h1 h10 t ht0 ht1 htne Kk M 0
  have fr := FlowRatio.flow_ratio K O F h1 h10 (WilsonCone.wl K O F t Kk (M + 2)) M s0.1 s0.2.1 s0.2.2
    (RatioStep.sigG K t h) sn st (WilsonRC.wl_RC K O F h1 h10 t ht0 ht1 htne Kk (M + 2)) (k + 4)
  have g : L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4)) := fr.1
  have hl : (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4)).length = FlowIter.itM M (k + 4) + 2 :=
    fr.2.2.1
  have rc : RatioStep.RC K O (pwR K h 88) (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4)) := fr.2.2.2
  refine ⟨g, rc, ?_⟩
  have hb : O.le (pwR K h 88) (pwR K (pwR K h 8) 4) := by
    rw [Migdal.pw_pw]; exact SmallQ.pw_anti K O h1 h h0 hle 32 56
  clear fr s0
  revert g hl rc
  generalize FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M (k + 4) = X
  intro g hl rc
  cases X with
  | nil => exact Nat.noConfusion hl
  | cons x0 Y =>
    have hx0 : x0 ≠ K.zero := g.2.1 0 (by rw [hl]; exact Nat.zero_lt_succ _)
    exact norm_bd K O F h1 _ _ (pn 88) (pn 8) hb x0 Y hx0 rc

end WilsonCone4

#print axioms WilsonCone4.RC_scale
#print axioms WilsonCone4.norm_bd
#print axioms WilsonCone4.wilson_cone4

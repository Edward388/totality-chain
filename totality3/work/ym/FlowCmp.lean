/-
  ym/FlowCmp — T45, G71/G72: comparison of two Migdal–Kadanoff flows at any coupling.
  If X and M are v-good lists of the same length with a nonincreasing and X = M·g (g >= 0 nonincreasing,
  i.e. X ≼_LR M), then after one MK step (two bond-moving products, then decimation) again
  mk(X) = mk(M)·g' with g' >= 0 nonincreasing (mk_cmp), and so X_k ≼_LR M_k at every step k (cmp_iter).
  Ingredients: HeatL1All.l1_all (L1 for v-good pairs at every level), the ratio form against a v-good reference
  (ratio_formB), DecLR.dec_LR, FlowStep.flow_step (both flows stay v-good). Lean 4 core only, no axioms.
-/
import ym.FlowIter

namespace FlowCmp

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)
include F

/-- X = B·g with g >= 0 nonincreasing -/
def Below (W B : List R) : Prop :=
  ∃ g : Nat → R, (∀ m, O.le (g (m + 1)) (g m)) ∧ (∀ m, O.le K.zero (g m)) ∧ (∀ k, co K W k = K.mul (co K B k) (g k))

/-- **LR comparison back to the ratio form** against a v-good reference of the same length -/
theorem ratio_formB (W B : List R) (L : Nat) (hW : W.length = L) (hB : B.length = L) (hBg : L1Full.Good K O B)
    (hW0 : ∀ k, O.le K.zero (co K W k))
    (hlr : ∀ n, O.le (K.mul (co K W (n + 1)) (co K B n)) (K.mul (co K W n) (co K B (n + 1)))) :
    Below K O W B := by
  have Bnn := hBg.1
  have Bne : ∀ k, k < L → co K B k ≠ K.zero := fun k hk => hBg.2.1 k (by rw [hB]; exact hk)
  have Wout : ∀ k, L ≤ k → co K W k = K.zero := fun k hk => HeatLR.co_out K W k (by rw [hW]; exact hk)
  refine ⟨fun k => K.mul (co K W k) (F.inv (co K B k)), fun m => ?_, fun m => ?_, fun k => ?_⟩
  · cases Nat.lt_or_ge (m + 1) L with
    | inl hm =>
      exact FlowIter.div_le K O F _ _ _ _ (Bnn m) (Bnn (m + 1)) (Bne m (Nat.lt_of_succ_lt hm)) (Bne (m + 1) hm) (hlr m)
    | inr hm =>
      show O.le (K.mul (co K W (m + 1)) (F.inv (co K B (m + 1)))) (K.mul (co K W m) (F.inv (co K B m)))
      rw [Wout (m + 1) hm, show K.mul K.zero (F.inv (co K B (m + 1))) = K.zero by lib_ring]
      cases Nat.lt_or_ge m L with
      | inl h => exact O.mul_nonneg _ _ (hW0 m) (F.inv_pos _ (Bnn m) (Bne m h))
      | inr h => rw [Wout m h, show K.mul K.zero (F.inv (co K B m)) = K.zero by lib_ring]; exact O.le_refl _
  · show O.le K.zero (K.mul (co K W m) (F.inv (co K B m)))
    cases Nat.lt_or_ge m L with
    | inl h => exact O.mul_nonneg _ _ (hW0 m) (F.inv_pos _ (Bnn m) (Bne m h))
    | inr h => rw [Wout m h, show K.mul K.zero (F.inv (co K B m)) = K.zero by lib_ring]; exact O.le_refl _
  · show co K W k = K.mul (co K B k) (K.mul (co K W k) (F.inv (co K B k)))
    cases Nat.lt_or_ge k L with
    | inl h =>
      have e := F.mul_inv _ (Bne k h)
      have r : K.mul (co K B k) (K.mul (co K W k) (F.inv (co K B k))) = K.mul (co K W k) (K.mul (co K B k) (F.inv (co K B k))) := by
        lib_ring
      rw [r, e]; lib_ring
    | inr h => rw [Wout k h]; lib_ring

/-- **one MK step keeps X ≼_LR M** (any coupling) -/
theorem mk_cmp (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mh : List R) (hXg : L1Full.Good K O X)
    (hMg : L1Full.Good K O Mh) (M : Nat) (hX : X.length = M + 2) (hM : Mh.length = M + 2)
    (haM : FlowStep.ANoninc K O Mh) (hb : Below K O X Mh) : Below K O (FlowStep.mk K O F X M) (FlowStep.mk K O F Mh M) := by
  obtain ⟨g, gd, gn, gx⟩ := hb
  -- first product
  have hZX := HeatSecondStep.len_prodL K X M
  have hZM := HeatSecondStep.len_prodL K Mh M
  have ZXg := L1Full.Good_prod K O X hXg M hX F
  have ZMg := L1Full.Good_prod K O Mh hMg M hM F
  have c1 : ∀ n, O.le (K.mul (co K (L1Full.prodL K X M) (n + 1)) (co K (L1Full.prodL K Mh M) n))
      (K.mul (co K (L1Full.prodL K X M) n) (co K (L1Full.prodL K Mh M) (n + 1))) := fun n => by
    rw [L1Full.co_prodL K X M hX, L1Full.co_prodL K X M hX, L1Full.co_prodL K Mh M hM, L1Full.co_prodL K Mh M hM]
    exact HeatL1All.l1_all K O F X Mh hXg hMg M hX hM g gd gn gx n
  obtain ⟨g1, g1d, g1n, g1x⟩ := ratio_formB K O F _ _ (2 * M + 3) hZX hZM ZMg ZXg.1 c1
  -- second product
  have hZX' : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := hZX
  have hZM' : (L1Full.prodL K Mh M).length = 2 * M + 1 + 2 := hZM
  have c2 : ∀ n, O.le (K.mul (co K (FlowStep.Ysq K X M) (n + 1)) (co K (FlowStep.Ysq K Mh M) n))
      (K.mul (co K (FlowStep.Ysq K X M) n) (co K (FlowStep.Ysq K Mh M) (n + 1))) := fun n => by
    have eX : ∀ t, co K (FlowStep.Ysq K X M) t = cgc K (L1Full.prodL K X M) (L1Full.prodL K X M) t :=
      L1Full.co_prodL K (L1Full.prodL K X M) (2 * M + 1) hZX'
    have eM : ∀ t, co K (FlowStep.Ysq K Mh M) t = cgc K (L1Full.prodL K Mh M) (L1Full.prodL K Mh M) t :=
      L1Full.co_prodL K (L1Full.prodL K Mh M) (2 * M + 1) hZM'
    rw [eX, eX, eM, eM]
    exact HeatL1All.l1_all K O F _ _ ZXg ZMg (2 * M + 1) hZX' hZM' g1 g1d g1n g1x n
  have YXg : L1Full.Good K O (FlowStep.Ysq K X M) := L1Full.Good_prod K O _ ZXg (2 * M + 1) hZX' F
  have YMg : L1Full.Good K O (FlowStep.Ysq K Mh M) := L1Full.Good_prod K O _ ZMg (2 * M + 1) hZM' F
  -- decimation
  have c3 := DecLR.dec_LR K O F h1 _ _ 0 YXg.1 YMg.1 (HeatMKClass.w_nn K O F h1 h10) c2
  -- back to the ratio form against mk(M), v-good by FlowStep
  have hl1 := FlowStep.len_mk K O F X M
  have hl2 := FlowStep.len_mk K O F Mh M
  have mkMpos : ∀ k, O.le K.zero (co K (FlowStep.mk K O F X M) k) := fun k => by
    show O.le K.zero (co K (decM K O F 0 (FlowStep.Ysq K X M)) k)
    rw [DimRow.decM_Yd K O F h1 h10]
    exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (CBLib.sq_nn K O _) (CBLib.sq_nn K O _))
  have mkMg := (FlowStep.flow_step K O F h1 h10 Mh hMg M hM haM).1
  exact ratio_formB K O F _ _ (4 * M + 5) hl1 hl2 mkMg mkMpos c3

/-- both flows in the class and X_k ≼_LR M_k -/
def Pair (X Mh : List R) (M : Nat) : Prop :=
  L1Full.Good K O X ∧ FlowStep.ANoninc K O X ∧ X.length = M + 2 ∧
  L1Full.Good K O Mh ∧ FlowStep.ANoninc K O Mh ∧ Mh.length = M + 2 ∧ Below K O X Mh

/-- **X_k ≼_LR M_k at every step of the two MK flows** -/
theorem cmp_iter (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mh : List R) (M : Nat)
    (h0 : Pair K O X Mh M) :
    ∀ k, Pair K O (FlowIter.itX K O F X M k) (FlowIter.itX K O F Mh M k) (FlowIter.itM M k)
  | 0 => h0
  | k + 1 => by
    have ⟨xg, xa, xl, mg, ma, ml, b⟩ := cmp_iter h1 h10 X Mh M h0 k
    have fx := FlowStep.flow_step K O F h1 h10 _ xg _ xl xa
    have fm := FlowStep.flow_step K O F h1 h10 _ mg _ ml ma
    exact ⟨fx.1, fx.2, FlowStep.len_mk K O F _ _, fm.1, fm.2, FlowStep.len_mk K O F _ _,
      mk_cmp K O F h1 h10 _ _ xg mg _ xl ml ma b⟩

end FlowCmp

#print axioms FlowCmp.ratio_formB
#print axioms FlowCmp.mk_cmp
#print axioms FlowCmp.cmp_iter

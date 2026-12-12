/-
  ym/FlowStep — T45, G44 flow class: one 4D Migdal–Kadanoff step (two bond-moving products, then decimation)
  keeps the class "v-good and a_n = X_n/(n+1) nonincreasing", for every list of every length.
  Ingredients: L1Full.Good_prod (products keep v-goodness), DimRow.prod_anoninc (products keep a nonincreasing),
  AAll.a_all ((A) at every index: the product's a is log-concave), DimRow.decM_good (decimation keeps VV and
  the base condition given a >= 0 nonincreasing and log-concave), and co(decM Y)_n = (n+1) a_n^4.
  Lean 4 core only, no axioms.
-/
import ym.AAll
import ym.DimRow
import ym.HeatSecondStep

namespace FlowStep

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem len_decM : ∀ (m : Nat) (a : List R), (decM K O F m a).length = a.length
  | _, [] => rfl
  | m, _ :: a => by
    show (decM K O F (m + 1) a).length + 1 = a.length + 1
    rw [len_decM (m + 1) a]

theorem mul_ne (F' : OField.OF K O) (h10 : K.one ≠ K.zero) (a b : R) (ha : a ≠ K.zero) (hb : b ≠ K.zero) : K.mul a b ≠ K.zero := fun h => by
  have e : a = K.mul (K.mul a b) (F'.inv b) := by
    rw [K.mul_assoc, F'.mul_inv b hb]; lib_ring
  rw [h] at e
  exact ha (e.trans (by lib_ring))

/-- the class: a_n = X_n/(n+1) nonincreasing (cross-multiplied) -/
def ANoninc (X : List R) : Prop := ∀ k, O.le (K.mul (co K X (k + 1)) (cN K (k + 1))) (K.mul (co K X k) (cN K (k + 2)))

/-- the two products Y = (X·X)·(X·X) -/
def Ysq (X : List R) (M : Nat) : List R := L1Full.prodL K (L1Full.prodL K X M) (2 * M + 1)

/-- the MK step: two products, then decimation -/
def mk (X : List R) (M : Nat) : List R := decM K O F 0 (Ysq K X M)

theorem fourth (h1 : O.le K.zero K.one) (u v c1 c2 : R) (hc1 : O.le K.zero c1) (hc2 : O.le K.zero c2)
    (h : O.le (K.mul (K.mul u u) (K.mul u u)) (K.mul (K.mul v v) (K.mul v v))) :
    O.le (K.mul (K.mul c2 (K.mul (K.mul u u) (K.mul u u))) c1) (K.mul (K.mul c1 (K.mul (K.mul v v) (K.mul v v))) c2) := by
  have w := O.mul_le_mul_right _ _ (K.mul c1 c2) h (O.mul_nonneg _ _ hc1 hc2)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring

theorem len_mk (X : List R) (M : Nat) : (mk K O F X M).length = 4 * M + 5 := by
  unfold mk Ysq
  rw [len_decM, HeatSecondStep.len_prodL]
  lib_nat

/-- **one MK step keeps the flow class** -/
theorem flow_step (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X : List R) (hXg : L1Full.Good K O X)
    (M : Nat) (hX : X.length = M + 2) (ha : ANoninc K O X) :
    L1Full.Good K O (mk K O F X M) ∧ ANoninc K O (mk K O F X M) := by
  -- the two products
  have hZl : (L1Full.prodL K X M).length = 2 * M + 1 + 2 := HeatSecondStep.len_prodL K X M
  have hZg := L1Full.Good_prod K O X hXg M hX F
  have hYg : L1Full.Good K O (Ysq K X M) := L1Full.Good_prod K O (L1Full.prodL K X M) hZg (2 * M + 1) hZl F
  have coZ := L1Full.co_prodL K X M hX
  have coY : ∀ t, co K (Ysq K X M) t = cgc K (L1Full.prodL K X M) (L1Full.prodL K X M) t :=
    L1Full.co_prodL K (L1Full.prodL K X M) (2 * M + 1) hZl
  -- a of Z nonincreasing
  have haZ : ANoninc K O (L1Full.prodL K X M) := fun k => by
    rw [coZ, coZ]; exact DimRow.prod_anoninc K O F h1 h10 X hXg M hX ha k
  have hY0 := hYg.1
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have ipos : ∀ k, O.le K.zero (F.inv (cN K (k + 1))) := fun k => F.inv_pos _ (nn _) (DimRow.cN_pos K O h1 h10 k)
  have mi : ∀ k, K.mul (cN K (k + 1)) (F.inv (cN K (k + 1))) = K.one := fun k => F.mul_inv _ (DimRow.cN_pos K O h1 h10 k)
  -- the decimation hypotheses for Y
  have hA : ∀ n, O.le K.zero (K.mul (co K (Ysq K X M) n) (F.inv (cN K (n + 1)))) := fun n => O.mul_nonneg _ _ (hY0 n) (ipos n)
  have hdec : ∀ n, O.le (K.mul (co K (Ysq K X M) (n + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (co K (Ysq K X M) n) (F.inv (cN K (n + 1)))) := by
    intro n
    have t : O.le (K.mul (co K (Ysq K X M) (n + 1)) (cN K (n + 1))) (K.mul (co K (Ysq K X M) n) (cN K (n + 1 + 1))) := by
      rw [coY, coY]; exact DimRow.prod_anoninc K O F h1 h10 _ hZg (2 * M + 1) hZl haZ n
    have w := O.mul_le_mul_right _ _ (K.mul (F.inv (cN K (n + 1))) (F.inv (cN K (n + 1 + 1)))) t
      (O.mul_nonneg _ _ (ipos n) (ipos (n + 1)))
    have e1 : K.mul (K.mul (co K (Ysq K X M) (n + 1)) (cN K (n + 1))) (K.mul (F.inv (cN K (n + 1))) (F.inv (cN K (n + 1 + 1))))
        = K.mul (K.mul (co K (Ysq K X M) (n + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (cN K (n + 1)) (F.inv (cN K (n + 1)))) := by lib_ring
    have e2 : K.mul (K.mul (co K (Ysq K X M) n) (cN K (n + 1 + 1))) (K.mul (F.inv (cN K (n + 1))) (F.inv (cN K (n + 1 + 1))))
        = K.mul (K.mul (co K (Ysq K X M) n) (F.inv (cN K (n + 1)))) (K.mul (cN K (n + 1 + 1)) (F.inv (cN K (n + 1 + 1)))) := by lib_ring
    rw [e1, e2, mi n, mi (n + 1)] at w
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  have hlc : ∀ n, O.le (K.mul (K.mul (co K (Ysq K X M) n) (F.inv (cN K (n + 1)))) (K.mul (co K (Ysq K X M) (n + 2)) (F.inv (cN K (n + 2 + 1)))))
      (K.mul (K.mul (co K (Ysq K X M) (n + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (co K (Ysq K X M) (n + 1)) (F.inv (cN K (n + 1 + 1))))) := by
    intro n
    have t := AAll.a_all K O _ hZg n
    rw [← coY, ← coY, ← coY, RingZ.castN_mul K (n + 2) (n + 2), RingZ.castN_mul K (n + 1) (n + 3)] at t
    have t' : O.le (K.mul (K.mul (cN K (n + 1 + 1)) (cN K (n + 1 + 1))) (K.mul (co K (Ysq K X M) n) (co K (Ysq K X M) (n + 2))))
        (K.mul (K.mul (cN K (n + 1)) (cN K (n + 2 + 1))) (K.mul (co K (Ysq K X M) (n + 1)) (co K (Ysq K X M) (n + 1)))) := t
    have hI : O.le K.zero (K.mul (K.mul (F.inv (cN K (n + 1))) (F.inv (cN K (n + 2 + 1)))) (K.mul (F.inv (cN K (n + 1 + 1))) (F.inv (cN K (n + 1 + 1))))) := O.mul_nonneg _ _ (O.mul_nonneg _ _ (ipos n) (ipos (n + 2))) (O.mul_nonneg _ _ (ipos (n + 1)) (ipos (n + 1)))
    have w := O.mul_le_mul_right _ _ _ t' hI
    have e1 : K.mul (K.mul (K.mul (cN K (n + 1 + 1)) (cN K (n + 1 + 1))) (K.mul (co K (Ysq K X M) n) (co K (Ysq K X M) (n + 2)))) (K.mul (K.mul (F.inv (cN K (n + 1))) (F.inv (cN K (n + 2 + 1)))) (K.mul (F.inv (cN K (n + 1 + 1))) (F.inv (cN K (n + 1 + 1)))))
        = K.mul (K.mul (K.mul (co K (Ysq K X M) n) (F.inv (cN K (n + 1)))) (K.mul (co K (Ysq K X M) (n + 2)) (F.inv (cN K (n + 2 + 1)))))
            (K.mul (K.mul (cN K (n + 1 + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (cN K (n + 1 + 1)) (F.inv (cN K (n + 1 + 1))))) := by
      lib_ring
    have e2 : K.mul (K.mul (K.mul (cN K (n + 1)) (cN K (n + 2 + 1))) (K.mul (co K (Ysq K X M) (n + 1)) (co K (Ysq K X M) (n + 1)))) (K.mul (K.mul (F.inv (cN K (n + 1))) (F.inv (cN K (n + 2 + 1)))) (K.mul (F.inv (cN K (n + 1 + 1))) (F.inv (cN K (n + 1 + 1)))))
        = K.mul (K.mul (K.mul (co K (Ysq K X M) (n + 1)) (F.inv (cN K (n + 1 + 1)))) (K.mul (co K (Ysq K X M) (n + 1)) (F.inv (cN K (n + 1 + 1)))))
            (K.mul (K.mul (cN K (n + 1)) (F.inv (cN K (n + 1)))) (K.mul (cN K (n + 2 + 1)) (F.inv (cN K (n + 2 + 1))))) := by
      lib_ring
    rw [e1, e2, mi n, mi (n + 1), mi (n + 2)] at w
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)) <;> lib_ring
  have dg := DimRow.decM_good K O F h1 h10 (Ysq K X M) hA hdec hlc hYg.2.2.1 hYg.2.2.2
  have eq := fun n => DimRow.decM_Yd K O F h1 h10 (Ysq K X M) n
  refine ⟨⟨fun j => ?_, fun j hj => ?_, dg.1, dg.2⟩, fun k => ?_⟩
  · show O.le K.zero (co K (decM K O F 0 (Ysq K X M)) j)
    rw [eq j]; exact O.mul_nonneg _ _ (nn _) (O.mul_nonneg _ _ (CBLib.sq_nn K O _) (CBLib.sq_nn K O _))
  · show co K (decM K O F 0 (Ysq K X M)) j ≠ K.zero
    have hjY : j < (Ysq K X M).length := by
      have := hj; unfold mk at this; rw [len_decM] at this; exact this
    have hy : co K (Ysq K X M) j ≠ K.zero := hYg.2.1 j hjY
    have han : K.mul (co K (Ysq K X M) j) (F.inv (cN K (j + 1))) ≠ K.zero :=
      mul_ne K O F h10 _ _ hy (OField.inv_ne K O F _ (DimRow.cN_pos K O h1 h10 j) h10)
    rw [eq j]
    exact mul_ne K O F h10 _ _ (DimRow.cN_pos K O h1 h10 j)
      (mul_ne K O F h10 _ _ (mul_ne K O F h10 _ _ han han) (mul_ne K O F h10 _ _ han han))
  · show O.le (K.mul (co K (decM K O F 0 (Ysq K X M)) (k + 1)) (cN K (k + 1))) (K.mul (co K (decM K O F 0 (Ysq K X M)) k) (cN K (k + 2)))
    rw [eq (k + 1), eq k]
    have s1 := DecVV.sq_mono K O _ _ (hA (k + 1)) (hdec k)
    have s2 := DecVV.sq_mono K O _ _ (O.mul_nonneg _ _ (hA (k + 1)) (hA (k + 1))) s1
    exact fourth K O h1 _ _ (cN K (k + 1)) (cN K (k + 2)) (nn _) (nn _) s2

end FlowStep

#print axioms FlowStep.len_decM
#print axioms FlowStep.mul_ne
#print axioms FlowStep.fourth
#print axioms FlowStep.len_mk
#print axioms FlowStep.flow_step

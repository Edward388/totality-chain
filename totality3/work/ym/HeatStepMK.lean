/-
  ym/HeatStepMK — T45, G78a (reduction): the heat-parameter improvement for general weights reduces to the heat
  list itself. If X ≼_LR M (FlowCmp.Below, both v-good, M with a nonincreasing) and mk(M) ≼_LR C, then
  mk(X) ≼_LR C — in particular with M = heat q and C = heat q′ (q′ < q the improved parameter).
  Lean 4 core only, no axioms.
-/
import ym.FlowCmp

namespace HeatStepMK

open YMChain LinkIntegral SU2Char QBinom HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **LR order is transitive** -/
theorem below_trans (W B C : List R) (h1 : FlowCmp.Below K O W B) (h2 : FlowCmp.Below K O B C) :
    FlowCmp.Below K O W C := by
  obtain ⟨g, gd, gn, gx⟩ := h1
  obtain ⟨h, hd, hn, hx⟩ := h2
  refine ⟨fun m => K.mul (h m) (g m), fun m => ?_, fun m => O.mul_nonneg _ _ (hn m) (gn m), fun k => ?_⟩
  · show O.le (K.mul (h (m + 1)) (g (m + 1))) (K.mul (h m) (g m))
    have a := O.mul_le_mul_right _ _ (h (m + 1)) (gd m) (hn (m + 1))
    have b := O.mul_le_mul_right _ _ (g m) (hd m) (gn m)
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) b))
    · lib_ring
    · lib_ring
  · show co K W k = K.mul (co K C k) (K.mul (h k) (g k))
    rw [gx k, hx k]; lib_ring

/-- **one MK step against a reference**: X ≼ M, mk M ≼ C ⇒ mk X ≼ C -/
theorem mk_step_ref (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mh C : List R) (hXg : L1Full.Good K O X)
    (hMg : L1Full.Good K O Mh) (M : Nat) (hX : X.length = M + 2) (hM : Mh.length = M + 2)
    (haM : FlowStep.ANoninc K O Mh) (hb : FlowCmp.Below K O X Mh)
    (hC : FlowCmp.Below K O (FlowStep.mk K O F Mh M) C) : FlowCmp.Below K O (FlowStep.mk K O F X M) C :=
  below_trans K O _ _ _ (FlowCmp.mk_cmp K O F h1 h10 X Mh hXg hMg M hX hM haM hb) hC

/-- LR order on the first N + 1 characters, cross-ratio form: W_{n+1}B_n ≤ W_nB_{n+1} for n < N -/
def BelowL (W B : List R) (N : Nat) : Prop :=
  ∀ n, n < N → O.le (K.mul (co K W (n + 1)) (co K B n)) (K.mul (co K W n) (co K B (n + 1)))

/-- BelowL is transitive through a reference with positive coefficients on [0, N] -/
theorem belowL_trans (W B C : List R) (N : Nat) (hBp : ∀ n, n ≤ N → O.le K.zero (co K B n))
    (hBne : ∀ n, n ≤ N → co K B n ≠ K.zero) (hW : ∀ n, O.le K.zero (co K W n)) (hC : ∀ n, O.le K.zero (co K C n))
    (h1 : BelowL K O W B N) (h2 : BelowL K O B C N) : BelowL K O W C N := by
  intro n hn
  have a := h1 n hn
  have b := h2 n hn
  have bp := hBp n (Nat.le_of_lt hn)
  have bne := hBne n (Nat.le_of_lt hn)
  -- W_{n+1}C_nB_n ≤ W_nB_{n+1}C_n ≤ W_nC_{n+1}B_n, then cancel B_n > 0
  refine O.pos_cancel _ _ (co K B n) bp bne ?_
  have a' := O.mul_le_mul_right _ _ (co K C n) a (hC n)
  have b' := O.mul_le_mul_right _ _ (co K W n) b (hW n)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a' (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ b' (TripleE.le_of_eq' K O _ _ ?_))))
  · lib_ring
  · lib_ring
  · lib_ring

/-- **LR with multiplicative slack**: if P ≤ W ≤ u·P on [0, N], P ≼ B (first N + 1 characters) and B ≼ C with
  margin u (u·B_{n+1}C_n ≤ B_nC_{n+1}), then W ≼ C on the first N + 1 characters -/
theorem belowL_slack (W P B C : List R) (N : Nat) (u : R)
    (hP : ∀ n, n ≤ N → O.le (co K P n) (co K W n)) (hW : ∀ n, n ≤ N → O.le (co K W n) (K.mul u (co K P n)))
    (hPn : ∀ n, O.le K.zero (co K P n)) (hBp : ∀ n, n ≤ N → O.le K.zero (co K B n))
    (hBne : ∀ n, n ≤ N → co K B n ≠ K.zero) (hC : ∀ n, O.le K.zero (co K C n)) (hu : O.le K.zero u)
    (h1 : BelowL K O P B N)
    (hm : ∀ n, n < N → O.le (K.mul u (K.mul (co K B (n + 1)) (co K C n))) (K.mul (co K B n) (co K C (n + 1)))) :
    BelowL K O W C N := by
  intro n hn
  have bp := hBp n (Nat.le_of_lt hn)
  have bne := hBne n (Nat.le_of_lt hn)
  refine O.pos_cancel _ _ (co K B n) bp bne ?_
  -- W_{n+1}C_nB_n ≤ u P_{n+1}C_nB_n ≤ u P_nB_{n+1}C_n ≤ P_nB_nC_{n+1} ≤ W_nB_nC_{n+1}
  have s1 := O.mul_le_mul_right _ _ (K.mul (co K C n) (co K B n)) (hW (n + 1) hn) (O.mul_nonneg _ _ (hC n) bp)
  have s2 := O.mul_le_mul_right _ _ (K.mul u (co K C n)) (h1 n hn) (O.mul_nonneg _ _ hu (hC n))
  have s3 := O.mul_le_mul_right _ _ (co K P n) (hm n hn) (hPn n)
  have s4 := O.mul_le_mul_right _ _ (K.mul (co K B n) (co K C (n + 1))) (hP n (Nat.le_of_lt hn))
    (O.mul_nonneg _ _ bp (hC (n + 1)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
    (O.le_trans _ _ _ s2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s3
    (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ s4 (TripleE.le_of_eq' K O _ _ ?_))))))))
  · lib_ring
  · lib_ring
  · lib_ring
  · lib_ring
  · lib_ring

end HeatStepMK

#print axioms HeatStepMK.below_trans
#print axioms HeatStepMK.mk_step_ref
#print axioms HeatStepMK.belowL_trans
#print axioms HeatStepMK.belowL_slack

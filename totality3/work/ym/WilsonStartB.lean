/-
  ym/WilsonStartB — T45, G78g route (B): the start of the ladder. The truncated Wilson weight wl t 28 L
  (β = 2t ≤ 8, v-good by WilsonGood4.wl_good8) lies below a VV-equality reference M′ of the same length as soon as
  the head cross inequalities hold for n < N and the reference tail ratio z_N dominates T/(N+1) ≥ t/(N+1)
  (WilsonHeatLR.wl_ratio_geo, RatioSeq.yr_le_of). Lean 4 core only, no axioms.
-/
import ym.RungB
import ym.WilsonHeatLR
import ym.WilsonGood4

namespace WilsonStartB

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the junction from the Wilson ratio bound**: (n+1)·σ ≥ T ≥ t (σ·b = a, T·b ≤ (N+1)·a) gives yr(wl) N ≤ σ -/
theorem wl_yr_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t σ : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (T a b N : Nat) (hb : 1 ≤ b) (htT : O.le t (cN K T)) (hσ : K.mul σ (cN K b) = cN K a) (hN : T * b ≤ (N + 1) * a)
    (Kk L : Nat) (hg : L1Full.Good K O (WilsonCone.wl K O F t Kk L)) (hNL : N < L) :
    O.le (RatioSeq.yr K O F (WilsonCone.wl K O F t Kk L) N) σ := by
  have hl : N < (WilsonCone.wl K O F t Kk L).length := by
    unfold WilsonCone.wl; rw [WilsonGood.len_lmap]; exact hNL
  exact RatioSeq.yr_le_of K O F _ N σ (hg.1 N) (hg.2.1 N hl)
    (WilsonHeatLR.wl_ratio_geo K O F h1 h10 t σ ht0 htne T a b N hb htT hσ hN Kk L)

/-- **the start of the ladder** (β = 2t ≤ 8, L = N + T′ + 1 ≥ 65): head cross inequalities for n < N, a
  VV-equality tail z with z_N = σ = a/b, (N+1)·a ≥ T·b, t ≤ T give wl t 28 L ≼ M′ -/
theorem wl_below_ref (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (ht : O.le (K.mul t t) (cN K 16)) (M' : List R) (hM'g : L1Full.Good K O M') (N T' : Nat) (hL : 65 ≤ N + T' + 1)
    (hM'l : M'.length = N + T' + 1)
    (hhead : ∀ n, n < N → O.le (K.mul (co K (WilsonCone.wl K O F t 28 (N + T' + 1)) (n + 1)) (co K M' n))
      (K.mul (co K (WilsonCone.wl K O F t 28 (N + T' + 1)) n) (co K M' (n + 1))))
    (z : Nat → R) (hz : ∀ n, N ≤ n → co K M' (n + 1) = K.mul (z n) (co K M' n))
    (hz0 : ∀ k, O.le K.zero (z (N + k))) (hzne : ∀ k, k < T' → z (N + k) ≠ K.zero)
    (hzd : ∀ k, k + 1 ≤ T' → O.le (z (N + (k + 1))) (z (N + k)))
    (hZ : ∀ k, k + 2 ≤ T' → K.mul (z (N + (k + 1))) (K.add K.one (K.mul (z (N + k)) (z (N + (k + 1)))))
      = K.mul (z (N + k)) (K.add K.one (K.mul (z (N + (k + 1))) (z (N + (k + 2))))))
    (hzE : z (N + T') = K.zero) (T a b : Nat) (hb : 1 ≤ b) (htT : O.le t (cN K T))
    (hσ : K.mul (z N) (cN K b) = cN K a) (hN : T * b ≤ (N + 1) * a) :
    FlowCmp.Below K O (WilsonCone.wl K O F t 28 (N + T' + 1)) M' := by
  have hg := WilsonGood4.wl_good8 K O F h1 h10 t ht0 htne ht (N + T' + 1) hL
  have hlen : (WilsonCone.wl K O F t 28 (N + T' + 1)).length = N + T' + 1 := by
    unfold WilsonCone.wl; rw [WilsonGood.len_lmap]
  have hNL : N < N + T' + 1 := Nat.lt_succ_of_le (Nat.le_add_right N T')
  exact RungB.below_of_ref K O F h10 _ M' hg hM'g N T' hlen hM'l hhead z hz hz0 hzne hzd hZ hzE
    (wl_yr_le K O F h1 h10 t (z N) ht0 htne T a b N hb htT hσ hN 28 (N + T' + 1) hg hNL)

end WilsonStartB

#print axioms WilsonStartB.wl_yr_le
#print axioms WilsonStartB.wl_below_ref

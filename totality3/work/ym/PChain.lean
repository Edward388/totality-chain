/-
  ym/PChain — T45, G56e-4b5 [T1] route (P): from the k-free cell conditions (PConvK) at w = q^{2S}
  (S = σ + 1), ζ = w·q^{2m+1}, q₂ = q², the j = 0 tail G_e = TailJ0.Gj (h = q^{d²}) is nonincreasing and convex
  from e = m on, in the form TailBigM.tj0_m takes:
      dec_form   G_e − G_{e+1} = q^{(S+e)²}·(p_e − p_{e+1} z_e),   z_e = q^{2(S+e)+1}
      z_le       z_{m+i} ≤ ζ ≤ w
      chain      L, M, 2M + N ≥ 0 at (ζ, q₂) and Ld, Md, 2Md + Nd ≥ 0 at w
                 ⇒ (∀ i, 0 ≤ −ΔG_{m+i}) ∧ (∀ i, −ΔG_{m+i+1} ≤ −ΔG_{m+i})
  Lean 4 core only, no axioms.
-/
import ym.PConvK

namespace PChain

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem dec_form (q : R) (σ e : Nat) :
    K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) e)
      = K.mul (pwR K q ((σ + 1 + e) * (σ + 1 + e)))
          (K.add (GConv.pe K σ e) (K.neg (K.mul (GConv.pe K σ (e + 1)) (pwR K q (2 * (σ + 1 + e) + 1))))) := by
  unfold BooleAlt.dlt
  rw [TailRatioQ.gj_form, TailRatioQ.gj_form]
  have ex1 : (σ + 1 + (e + 1)) * (σ + 1 + (e + 1)) = (σ + 1 + e) * (σ + 1 + e) + (2 * (σ + 1 + e) + 1) := by lib_nat
  rw [ex1]
  generalize (σ + 1 + e) * (σ + 1 + e) = D
  generalize 2 * (σ + 1 + e) + 1 = E
  rw [GKS.pwR_add K q D E]
  unfold GConv.pe
  generalize pwR K q D = P
  generalize pwR K q E = z
  lib_ring

/-- a·b ≤ a for 0 ≤ a, b ≤ 1 -/
theorem mul_le_self (a b : R) (ha : O.le K.zero a) (hb : O.le b K.one) : O.le (K.mul a b) a := by
  have t := O.mul_le_mul_right _ _ a hb ha
  rw [K.mul_comm b a, K.one_mul] at t
  exact t

/-- x ≤ y ⇒ a − y ≤ a − x -/
theorem sub_mono (a x y : R) (h : O.le x y) : O.le (K.add a (K.neg y)) (K.add a (K.neg x)) := by
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ (BDom.subNN K O _ _ h) (N0Close.le_eq K O _ _ ?_)
  lib_ring

theorem z_le (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ m i : Nat) :
    O.le (pwR K q (2 * (σ + 1 + (m + i)) + 1)) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))
    ∧ O.le (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q (2 * (σ + 1))) := by
  have ex : 2 * (σ + 1 + (m + i)) + 1 = 2 * (σ + 1) + ((2 * m + 1) + 2 * i) := by lib_nat
  have hw := BDom.pwN K O h1 q hq0 (2 * (σ + 1))
  have ha := BDom.pwN K O h1 q hq0 (2 * m + 1)
  refine ⟨?_, mul_le_self K O _ _ hw (BDom.pwL K O q hq0 hq1 _)⟩
  rw [ex, GKS.pwR_add K q (2 * (σ + 1)) ((2 * m + 1) + 2 * i), GKS.pwR_add K q (2 * m + 1) (2 * i)]
  have t := mul_le_self K O _ _ ha (BDom.pwL K O q hq0 hq1 (2 * i))
  have t2 := O.mul_le_mul_right _ _ (pwR K q (2 * (σ + 1))) t hw
  rw [K.mul_comm (K.mul (pwR K q (2 * m + 1)) (pwR K q (2 * i))) (pwR K q (2 * (σ + 1))),
    K.mul_comm (pwR K q (2 * m + 1)) (pwR K q (2 * (σ + 1)))] at t2
  exact t2

theorem chain (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ m : Nat)
    (hL : O.le K.zero (PConvK.Lq K (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
    (hM : O.le K.zero (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
    (hN : O.le K.zero (K.add (K.add (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))
      (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
      (PConvK.Nq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))))
    (hLd : O.le K.zero (PConvK.Ld K (pwR K q (2 * (σ + 1)))))
    (hMd : O.le K.zero (PConvK.Md K m (pwR K q (2 * (σ + 1)))))
    (hNd : O.le K.zero (K.add (K.add (PConvK.Md K m (pwR K q (2 * (σ + 1)))) (PConvK.Md K m (pwR K q (2 * (σ + 1)))))
      (PConvK.Nd K m (pwR K q (2 * (σ + 1)))))) :
    (∀ i, O.le K.zero (K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) (m + i))))
    ∧ (∀ i, O.le (K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) (m + (i + 1))))
      (K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) (m + i)))) := by
  have hw := BDom.pwN K O h1 q hq0 (2 * (σ + 1))
  -- p_{e+1}·z ≤ p_{e+1}·w for z ≤ w
  have pz : ∀ (e : Nat) (z : R), O.le z (pwR K q (2 * (σ + 1))) →
      O.le (K.mul (GConv.pe K σ e) z) (K.mul (GConv.pe K σ e) (pwR K q (2 * (σ + 1)))) := by
    intro e z hz
    have t := O.mul_le_mul_right _ _ (GConv.pe K σ e) hz (GConv.pe_nn K O h1 σ e)
    rw [K.mul_comm z, K.mul_comm (pwR K q (2 * (σ + 1)))] at t
    exact t
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [dec_form]
    have zl := z_le K O h1 q hq0 hq1 σ m i
    have d := PConvK.dk K O h1 σ m i (pwR K q (2 * (σ + 1))) hLd hMd hNd
    exact O.mul_nonneg _ _ (BDom.pwN K O h1 q hq0 _)
      (O.le_trans _ _ _ d (sub_mono K O _ _ _ (pz (m + i + 1) _ (O.le_trans _ _ _ zl.1 zl.2))))
  · have zl := z_le K O h1 q hq0 hq1 σ m i
    have hζ0 : O.le K.zero (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) :=
      O.mul_nonneg _ _ hw (BDom.pwN K O h1 q hq0 _)
    -- q₂ζ ≤ w
    have hqζ : O.le (K.mul (pwR K q 2) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) (pwR K q (2 * (σ + 1))) := by
      have t := mul_le_self K O _ _ hζ0 (BDom.pwL K O q hq0 hq1 2)
      rw [K.mul_comm (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)] at t
      exact O.le_trans _ _ _ t zl.2
    have d1 := PConvK.dk K O h1 σ m (i + 1) (pwR K q (2 * (σ + 1))) hLd hMd hNd
    have hcb : O.le (K.mul (K.mul (pwR K q 2) (GConv.pe K σ (m + i + 1 + 1))) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))))
        (GConv.pe K σ (m + i + 1)) := by
      have t := pz (m + i + 1 + 1) _ hqζ
      have e1 : K.mul (K.mul (pwR K q 2) (GConv.pe K σ (m + i + 1 + 1))) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))
          = K.mul (GConv.pe K σ (m + i + 1 + 1)) (K.mul (pwR K q 2) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) := by
        lib_ring
      rw [e1]
      exact O.le_trans _ _ _ t (DiagCIg.le_of_sub K O _ _ d1)
    exact GConv.dec_of K O _ (m + i)
      (GConv.conv_of K O h1 q hq0 σ (m + i) _ zl.1 hcb (PConvK.qk K O h1 σ m i _ _ hL hM hN))

end PChain

#print axioms PChain.dec_form
#print axioms PChain.mul_le_self
#print axioms PChain.sub_mono
#print axioms PChain.z_le
#print axioms PChain.chain

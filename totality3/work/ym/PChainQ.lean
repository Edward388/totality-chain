/-
  ym/PChainQ — T45, G56e-4b5 [T1] (R2a-7d): PChain.chain with the monotonicity conditions Ld, Md, 2Md + Nd taken at
  ζ = w·q^{2m+1} instead of w (the proof only uses z_e ≤ ζ and q²ζ ≤ ζ), so Md = m − (m+1)ζ no longer forces m ≥ w/(1 − w):
      chain   L, M, 2M + N ≥ 0 at (ζ, q²) and Ld, Md, 2Md + Nd ≥ 0 at ζ
              ⇒ (∀ i, 0 ≤ −ΔG_{m+i}) ∧ (∀ i, −ΔG_{m+i+1} ≤ −ΔG_{m+i})
  Lean 4 core only, no axioms.
-/
import ym.PChain

namespace PChainQ

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem chain (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ m : Nat)
    (hL : O.le K.zero (PConvK.Lq K (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
    (hM : O.le K.zero (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
    (hN : O.le K.zero (K.add (K.add (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))
      (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
      (PConvK.Nq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))))
    (hLd : O.le K.zero (PConvK.Ld K (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))))
    (hMd : O.le K.zero (PConvK.Md K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))))
    (hNd : O.le K.zero (K.add (K.add (PConvK.Md K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) (PConvK.Md K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))))
      (PConvK.Nd K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))))) :
    (∀ i, O.le K.zero (K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) (m + i))))
    ∧ (∀ i, O.le (K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) (m + (i + 1))))
      (K.neg (BooleAlt.dlt K (TailJ0.Gj K (T1a.hq K q) σ) (m + i)))) := by
  have hw := BDom.pwN K O h1 q hq0 (2 * (σ + 1))
  have hζ0 : O.le K.zero (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) := O.mul_nonneg _ _ hw (BDom.pwN K O h1 q hq0 _)
  -- p_e·z ≤ p_e·ζ for z ≤ ζ
  have pz : ∀ (e : Nat) (z : R), O.le z (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) →
      O.le (K.mul (GConv.pe K σ e) z) (K.mul (GConv.pe K σ e) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) := by
    intro e z hz
    have t := O.mul_le_mul_right _ _ (GConv.pe K σ e) hz (GConv.pe_nn K O h1 σ e)
    rw [K.mul_comm z, K.mul_comm (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))] at t
    exact t
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [PChain.dec_form]
    have d := PConvK.dk K O h1 σ m i (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) hLd hMd hNd
    have zz : O.le (pwR K q (2 * (σ + 1 + (m + i)) + 1)) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) := (PChain.z_le K O h1 q hq0 hq1 σ m i).1
    exact O.mul_nonneg _ _ (BDom.pwN K O h1 q hq0 _)
      (O.le_trans _ _ _ d (PChain.sub_mono K O _ _ _ (pz (m + i + 1) _ zz)))
  · have zl := PChain.z_le K O h1 q hq0 hq1 σ m i
    -- q₂ζ ≤ ζ
    have hqζ : O.le (K.mul (pwR K q 2) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) := by
      have t := PChain.mul_le_self K O _ _ hζ0 (BDom.pwL K O q hq0 hq1 2)
      rw [K.mul_comm (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)] at t
      exact t
    have d1 := PConvK.dk K O h1 σ m (i + 1) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) hLd hMd hNd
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

end PChainQ

#print axioms PChainQ.chain

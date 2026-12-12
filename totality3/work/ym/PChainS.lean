/-
  ym/PChainS — T45, G56e-4b5 [T1] (R2a-6): PChain.chain with the σ-absorbed conditions of PConvS
  (σ·2M + (2M + N) ≥ 0 in place of 2M + N ≥ 0, and the same for the w-conditions):
      chainS   L, M, σ·2M + (2M + N) ≥ 0 at (ζ, q₂) and Ld, Md, σ·2Md + (2Md + Nd) ≥ 0 at w
               ⇒ (∀ i, 0 ≤ −ΔG_{m+i}) ∧ (∀ i, −ΔG_{m+i+1} ≤ −ΔG_{m+i})
  Lean 4 core only, no axioms.
-/
import ym.PChain
import ym.PConvS

namespace PChainS

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem chainS (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (σ m : Nat)
    (hL : O.le K.zero (PConvK.Lq K (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
    (hM : O.le K.zero (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
    (hN : O.le K.zero (K.add (K.mul (cN K σ) (K.add (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))
      (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))))
      (K.add (K.add (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2))
      (PConvK.Mq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))
      (PConvK.Nq K m (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)))))
    (hLd : O.le K.zero (PConvK.Ld K (pwR K q (2 * (σ + 1)))))
    (hMd : O.le K.zero (PConvK.Md K m (pwR K q (2 * (σ + 1)))))
    (hNd : O.le K.zero (K.add (K.mul (cN K σ) (K.add (PConvK.Md K m (pwR K q (2 * (σ + 1)))) (PConvK.Md K m (pwR K q (2 * (σ + 1))))))
      (K.add (K.add (PConvK.Md K m (pwR K q (2 * (σ + 1)))) (PConvK.Md K m (pwR K q (2 * (σ + 1)))))
      (PConvK.Nd K m (pwR K q (2 * (σ + 1))))))) :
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
  · rw [PChain.dec_form]
    have zl := PChain.z_le K O h1 q hq0 hq1 σ m i
    have d := PConvS.dks K O h1 σ m i (pwR K q (2 * (σ + 1))) hLd hMd hNd
    exact O.mul_nonneg _ _ (BDom.pwN K O h1 q hq0 _)
      (O.le_trans _ _ _ d (PChain.sub_mono K O _ _ _ (pz (m + i + 1) _ (O.le_trans _ _ _ zl.1 zl.2))))
  · have zl := PChain.z_le K O h1 q hq0 hq1 σ m i
    have hζ0 : O.le K.zero (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) :=
      O.mul_nonneg _ _ hw (BDom.pwN K O h1 q hq0 _)
    -- q₂ζ ≤ w
    have hqζ : O.le (K.mul (pwR K q 2) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) (pwR K q (2 * (σ + 1))) := by
      have t := PChain.mul_le_self K O _ _ hζ0 (BDom.pwL K O q hq0 hq1 2)
      rw [K.mul_comm (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))) (pwR K q 2)] at t
      exact O.le_trans _ _ _ t zl.2
    have d1 := PConvS.dks K O h1 σ m (i + 1) (pwR K q (2 * (σ + 1))) hLd hMd hNd
    have hcb : O.le (K.mul (K.mul (pwR K q 2) (GConv.pe K σ (m + i + 1 + 1))) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1))))
        (GConv.pe K σ (m + i + 1)) := by
      have t := pz (m + i + 1 + 1) _ hqζ
      have e1 : K.mul (K.mul (pwR K q 2) (GConv.pe K σ (m + i + 1 + 1))) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))
          = K.mul (GConv.pe K σ (m + i + 1 + 1)) (K.mul (pwR K q 2) (K.mul (pwR K q (2 * (σ + 1))) (pwR K q (2 * m + 1)))) := by
        lib_ring
      rw [e1]
      exact O.le_trans _ _ _ t (DiagCIg.le_of_sub K O _ _ d1)
    exact GConv.dec_of K O _ (m + i)
      (GConv.conv_of K O h1 q hq0 σ (m + i) _ zl.1 hcb (PConvS.qks K O h1 σ m i _ _ hL hM hN))

end PChainS

#print axioms PChainS.chainS

/-
  ym/GConv — T45, G56e-4b5 [T1] route (P): convexity of the j = 0 tail sequence G_e = p_e q^{(S+e)²}
  (p_e = e(2S + e), S = σ + 1, h = q^{d²}) as a quadratic in z_e = q^{2(S+e)+1}:
      conv_form   G_e + G_{e+2} − 2G_{e+1} = q^{(S+e)²} · (p_e − 2p_{e+1} z_e + q² p_{e+2} z_e²)
      conv_of     z_e ≤ ζ, q² p_{e+2} ζ ≤ p_{e+1}, 0 ≤ Q_e(ζ)  ⇒  2G_{e+1} ≤ G_e + G_{e+2}   (QuadMono)
      dec_of      0 ≤ H_e + H_{e+2} − 2H_{e+1}  ⇒  −ΔH_{e+1} ≤ −ΔH_e   (any sequence; the hdec of TailBigM)
  Lean 4 core only, no axioms.
-/
import ym.TailRatioQ
import ym.QuadMono

namespace GConv

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- p_e = e(2S + e), S = σ + 1 -/
def pe (σ e : Nat) : R := K.mul (cN K e) (K.add (K.mul (cN K 2) (cN K (σ + 1))) (cN K e))

theorem conv_form (q : R) (σ e : Nat) :
    K.add (K.add (TailJ0.Gj K (T1a.hq K q) σ e) (TailJ0.Gj K (T1a.hq K q) σ (e + 1 + 1)))
        (K.neg (K.add (TailJ0.Gj K (T1a.hq K q) σ (e + 1)) (TailJ0.Gj K (T1a.hq K q) σ (e + 1))))
      = K.mul (pwR K q ((σ + 1 + e) * (σ + 1 + e)))
          (K.add (K.add (pe K σ e) (K.neg (K.mul (K.add (pe K σ (e + 1)) (pe K σ (e + 1))) (pwR K q (2 * (σ + 1 + e) + 1)))))
            (K.mul (K.mul (pwR K q 2) (pe K σ (e + 1 + 1)))
              (K.mul (pwR K q (2 * (σ + 1 + e) + 1)) (pwR K q (2 * (σ + 1 + e) + 1))))) := by
  rw [TailRatioQ.gj_form, TailRatioQ.gj_form, TailRatioQ.gj_form]
  have ex1 : (σ + 1 + (e + 1)) * (σ + 1 + (e + 1)) = (σ + 1 + e) * (σ + 1 + e) + (2 * (σ + 1 + e) + 1) := by lib_nat
  have ex2 : (σ + 1 + (e + 1 + 1)) * (σ + 1 + (e + 1 + 1))
      = (σ + 1 + e) * (σ + 1 + e) + ((2 * (σ + 1 + e) + 1) + (2 * (σ + 1 + e) + 1) + 2) := by lib_nat
  rw [ex1, ex2]
  generalize (σ + 1 + e) * (σ + 1 + e) = D
  generalize 2 * (σ + 1 + e) + 1 = E
  rw [GKS.pwR_add K q D E, GKS.pwR_add K q D (E + E + 2), GKS.pwR_add K q (E + E) 2, GKS.pwR_add K q E E]
  unfold pe
  generalize pwR K q D = P
  generalize pwR K q E = z
  generalize pwR K q 2 = q2
  lib_ring

theorem pe_nn (h1 : O.le K.zero K.one) (σ e : Nat) : O.le K.zero (pe K σ e) :=
  O.mul_nonneg _ _ (BDom.cnn K O h1 e)
    (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (BDom.cnn K O h1 2) (BDom.cnn K O h1 (σ + 1))) (BDom.cnn K O h1 e))

theorem conv_of (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (σ e : Nat) (ζ : R)
    (hz : O.le (pwR K q (2 * (σ + 1 + e) + 1)) ζ)
    (hcb : O.le (K.mul (K.mul (pwR K q 2) (pe K σ (e + 1 + 1))) ζ) (pe K σ (e + 1)))
    (hQ : O.le K.zero (K.add (K.add (pe K σ e) (K.neg (K.mul (K.add (pe K σ (e + 1)) (pe K σ (e + 1))) ζ)))
      (K.mul (K.mul (pwR K q 2) (pe K σ (e + 1 + 1))) (K.mul ζ ζ)))) :
    O.le K.zero (K.add (K.add (TailJ0.Gj K (T1a.hq K q) σ e) (TailJ0.Gj K (T1a.hq K q) σ (e + 1 + 1)))
        (K.neg (K.add (TailJ0.Gj K (T1a.hq K q) σ (e + 1)) (TailJ0.Gj K (T1a.hq K q) σ (e + 1))))) := by
  rw [conv_form]
  exact O.mul_nonneg _ _ (BDom.pwN K O h1 q hq0 _)
    (QuadMono.quad_mono K O _ _ _ _ ζ (O.mul_nonneg _ _ (BDom.pwN K O h1 q hq0 2) (pe_nn K O h1 σ (e + 1 + 1)))
      (BDom.pwN K O h1 q hq0 _) hz hcb hQ)

theorem dec_of (H : Nat → R) (e : Nat)
    (hc : O.le K.zero (K.add (K.add (H e) (H (e + 1 + 1))) (K.neg (K.add (H (e + 1)) (H (e + 1)))))) :
    O.le (K.neg (BooleAlt.dlt K H (e + 1))) (K.neg (BooleAlt.dlt K H e)) := by
  apply DiagCIg.le_of_sub K O
  refine O.le_trans _ _ _ hc (N0Close.le_eq K O _ _ ?_)
  unfold BooleAlt.dlt
  lib_ring

end GConv

#print axioms GConv.conv_form
#print axioms GConv.pe_nn
#print axioms GConv.conv_of
#print axioms GConv.dec_of

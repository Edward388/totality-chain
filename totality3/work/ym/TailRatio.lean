/-
  ym/TailRatio — T45, G56e-4b5 [T1], large L: the hypotheses of TailBig.tj0_big follow from a ratio bound.
  If G_e ≥ 0 and 2G_{e+2} ≤ G_{e+1} for all e (stated as e+1+1), then −ΔG_{i+1} ≥ 0 and −ΔG_{i+1} is nonincreasing
  (G_{i+1} + G_{i+3} ≥ 2G_{i+2} since 2G_{i+2} ≤ G_{i+1}, G_{i+3} ≥ 0), so
      tj0_half   G_1 ≤ T_σ,n+1(φ_S)
  Lean 4 core only, no axioms.
-/
import ym.TailBig
import ym.DiagCIg

namespace TailRatio

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem tj0_half (h : Nat → R) (σ : Nat)
    (hpos : ∀ e, O.le K.zero (TailJ0.Gj K h σ (e + 1)))
    (hr : ∀ e, O.le (K.mul (K.add K.one K.one) (TailJ0.Gj K h σ (e + 1 + 1))) (TailJ0.Gj K h σ (e + 1))) (n : Nat) :
    O.le (TailJ0.Gj K h σ 1) (AltSplit.Tl K (TailLin.phi K h (cN K (σ + 1))) σ (n + 1)) := by
  apply TailBig.tj0_big K O h σ
  · intro i
    -- −ΔG_{i+1} = G_{i+1} − G_{i+2} ≥ G_{i+2} ≥ 0
    show O.le K.zero (K.neg (K.add (TailJ0.Gj K h σ (i + 1 + 1)) (K.neg (TailJ0.Gj K h σ (i + 1)))))
    have a := BDom.subNN K O _ _ (hr i)
    have b := HeatGoodL.add_nn K O _ _ a (hpos (i + 1))
    refine O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_)
    show K.add (K.add (TailJ0.Gj K h σ (i + 1)) (K.neg (K.mul (K.add K.one K.one) (TailJ0.Gj K h σ (i + 1 + 1)))))
        (TailJ0.Gj K h σ (i + 1 + 1))
      = K.neg (K.add (TailJ0.Gj K h σ (i + 1 + 1)) (K.neg (TailJ0.Gj K h σ (i + 1))))
    lib_ring
  · intro i
    -- −ΔG_{i+2} ≤ −ΔG_{i+1}  ⇔  0 ≤ G_{i+1} − 2G_{i+2} + G_{i+3}
    show O.le (K.neg (K.add (TailJ0.Gj K h σ (i + 1 + 1 + 1)) (K.neg (TailJ0.Gj K h σ (i + 1 + 1)))))
      (K.neg (K.add (TailJ0.Gj K h σ (i + 1 + 1)) (K.neg (TailJ0.Gj K h σ (i + 1)))))
    have a := BDom.subNN K O _ _ (hr i)
    have b := HeatGoodL.add_nn K O _ _ a (hpos (i + 1 + 1))
    apply DiagCIg.le_of_sub K O
    refine O.le_trans _ _ _ b (N0Close.le_eq K O _ _ ?_)
    show K.add (K.add (TailJ0.Gj K h σ (i + 1)) (K.neg (K.mul (K.add K.one K.one) (TailJ0.Gj K h σ (i + 1 + 1)))))
        (TailJ0.Gj K h σ (i + 1 + 1 + 1)) = _
    lib_ring

end TailRatio

#print axioms TailRatio.tj0_half

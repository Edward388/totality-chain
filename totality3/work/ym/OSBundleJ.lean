/-
  ym/OSBundleJ — T45, G41: one statement for the flowed weight after j Migdal steps from Cone(2⁻⁸) on Z⁴:
  (i) the weight is within 2^{-(16j+29)} of 1 (positive), (ii) it is reflection positive on unit quaternions,
  (iii) it has the infinite-volume Cauchy estimate and clustering with decay 2^{-(7+16j)}. Lean 4 core only, no axioms.
-/
import ym.GapBothJ
import ym.RPFlow
import ym.WeightPosJ

namespace OSBundleJ

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

theorem os_bundle_j (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (a0 : List R) (ha0 : ConeBound.Bd K O (pwR K h 8) 0 (K.one :: a0)) (Lm j : Nat) :
    (∀ χ : Nat → R, (∀ n, O.le (K.neg (cN K (n + 1))) (χ n) ∧ O.le (χ n) (cN K (n + 1))) →
      O.le K.zero (K.add K.one (SU2Char.dot K 1 (MigdalCone.mkIt K O F Lm a0 j) χ))) ∧
    (∀ (Fx : CxPair.SU R → R) (xs : List (CxPair.SU R)), (∀ x, memL x xs → CxPair.snrm K x = K.one) →
      ∀ s, O.le K.zero s → O.le K.zero (RPDot.Q K Fx xs (fun x y => K.add s (K.mul s
        (SU2Char.dot K 1 (MigdalCone.mkIt K O F Lm a0 j) (fun n => RPDot.chiK K n x y)))))) ∧
    GapBothJ.Both K O F H 4 5 (6 + 16 * j) h (MigdalCone.mkIt K O F Lm a0 j) :=
  ⟨fun χ hχ => (WeightPosJ.weight_pos_j K O F h1 h10 h hh h0 a0 ha0 Lm j χ hχ).2.2,
   fun Fx xs hu s hs => RPFlow.rp_flow_j K O F h1 h10 h hh h0 a0 ha0 Lm j Fx xs hu s hs,
   GapBothJ.both_flow_d4_j K O F H DH h1 h10 h hh h0 a0 ha0 Lm j⟩

end OSBundleJ

#print axioms OSBundleJ.os_bundle_j

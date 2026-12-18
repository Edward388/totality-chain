/-
  ym/GapBothBoxFlow16JR — T45, G40: Z⁴, every β ∈ [0,16], every truncation 60 + m: there is k₀ ≤ 35 such that for every j
  the flowed weight after k₀ + j Migdal steps is reflection positive (on unit quaternions, any normalisation s ≥ 0) AND
  has the box-order Cauchy estimate and clustering with decay 2^{-(7+16j)}. Lean 4 core only, no axioms.
-/
import ym.GapBothBoxFlow16J
import ym.RPFlow

namespace GapBothBoxFlow16JR

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **β ∈ [0,16]: reflection positivity + Cauchy estimate + clustering (decay 2^{-(7+16j)}) for one flowed weight.** -/
theorem both_rp_flow16J (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 8)) (mm : Nat) :
    ∃ k0, k0 ≤ 35 ∧ ∀ j,
      FlowAfterJ.BoxBoth K O F H h j (MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (60 + mm) 11).tail (k0 + j)) ∧
      ∀ (Fx : CxPair.SU R → R) (xs : List (CxPair.SU R)), (∀ x, memL x xs → CxPair.snrm K x = K.one) →
        ∀ s, O.le K.zero s → O.le K.zero (RPDot.Q K Fx xs (fun x y => K.add s (K.mul s
          (SU2Char.dot K 1 (MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (60 + mm) 11).tail (k0 + j))
            (fun n => RPDot.chiK K n x y))))) := by
  obtain ⟨k0, hk, hk0⟩ := Cover16T8B.cover16T8 K O F h1 h10 h hh h0 t ht0 ht mm
  exact ⟨k0, hk, fun j => ⟨FlowAfterJ.after_k K O F H DH h1 h10 h hh h0 10 _ k0 (hk0 0) j,
    fun Fx xs hu s hs => RPFlow.rp_of_cone K O F h1 h10 _ _ (hk0 j) Fx xs hu s hs⟩⟩

end GapBothBoxFlow16JR

#print axioms GapBothBoxFlow16JR.both_rp_flow16J

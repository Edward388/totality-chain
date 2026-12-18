/-
  ym/GapBothBoxFlow16J — T45, G34: Z⁴, β ∈ [0,16], every truncation 60 + m: the flow enters Cone(2⁻⁸) at some step k₀ ≤ 35
  (Cover16T8B), and for every j the weight after k₀ + j steps has the box-order Cauchy estimate and clustering with decay
  2^{-(7+16j)} (FlowAfterJ.after_k): the lattice mass grows linearly along the flow. Lean 4 core only, no axioms.
-/
import ym.FlowAfterJ
import ym.Cover16T8B

namespace GapBothBoxFlow16J

open YMChain LinkIntegral GKS LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed
  Dup DupAlg AreaG Join Reach HaarStr HaarPoly AreaH DupH DupAlgH GapG GapH InjCount ZdLinks ZdDegree ZdDist OField Volume
  WilsonCauchy SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O) {G : Type} {L : Nat} (H : Haar K O G L)

/-- **Z⁴, β ∈ [0,16], every truncation:** ∃ k₀ ≤ 35, ∀ j, BoxBoth j at step k₀ + j (decay 2^{-(7+16j)}). -/
theorem both_box_flow16J (DH : DupHaar K O H) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero)
    (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 8)) (mm : Nat) :
    ∃ k0, k0 ≤ 35 ∧ ∀ j, FlowAfterJ.BoxBoth K O F H h j
      (MigdalCone.mkIt K O F 10 (WilsonCone.wl K O F t (60 + mm) 11).tail (k0 + j)) := by
  obtain ⟨k0, hk, hk0⟩ := Cover16T8B.cover16T8 K O F h1 h10 h hh h0 t ht0 ht mm
  exact ⟨k0, hk, fun j => FlowAfterJ.after_k K O F H DH h1 h10 h hh h0 10 _ k0 (hk0 0) j⟩

end GapBothBoxFlow16J

#print axioms GapBothBoxFlow16J.both_box_flow16J

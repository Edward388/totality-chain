/-
  ns/Enst2DStep.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, one step): for two consecutive fields a, a'
  of the two-dimensional class (ns/Plane2DS.TwoD) whose midpoint field is real, the stretching term of the
  enstrophy step identity (ns/CNEnstQ.enst_id) is zero, so one approximate Crank--Nicolson step can raise the
  enstrophy only through the residual:
      sum |k|^2 |a'_k|^2 <= sum |k|^2 |a_k|^2 + 2 sum |k|^2 <m_k, r_k>,   m = (a + a')/2, r = cnRes.
  On the plane k_3 = 0 the weight |k|^2 of ns/GalerkinQ is k_1^2 + k_2^2 (ns/Triad2D.k2q); off the plane the fields
  vanish. Then ns/Enst2DOrth.enst_orth.
    k2_plane       |k|^2 = k_1^2 + k_2^2 on the plane
    mid_twoD       the midpoint of two-dimensional fields is two-dimensional
    stretch_zero   sum |k|^2 <u_k, N(u)_k> = 0 for real two-dimensional u
    enst2d_le      the statement
  Lean 4 core plus ns/CNEnstQ, ns/Enst2DOrth, ns/Plane2DS, ns/DualQuad. Proofs by hand.
-/
import ns.CNEnstQ
import ns.Enst2DOrth
import ns.Plane2DS
import ns.DualQuad

namespace Enst2DStep
open LibRat LibRing GalerkinQ FlatV GalerkinCN CrossBasis ModeBesselZ Triad2D Plane2D Plane2DN Plane2DS Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|k|^2 = k_1^2 + k_2^2 on the plane.** -/
theorem k2_plane (k : K3) (h3 : k.2.2 = 0) : k2 k = k2q k := by
  have e : k2 k = qI (dot3 k k) := rfl
  rw [e, qI_dot k k, h3]
  show A (A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))) (M ratR.zero ratR.zero)
    = A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))
  lib_ring

/-- **The midpoint of two-dimensional fields is two-dimensional.** -/
theorem mid_twoD (a a' : K3 → V) (ψ ψ' : K3 → Cx) (ha : TwoD a ψ) (ha' : TwoD a' ψ') :
    TwoD (mid a a') (fun k => csc halfQ (cadd (ψ k) (ψ' k))) := by
  intro k
  refine ⟨?_, fun hk => ?_⟩
  · show vsc halfQ (vadd (a k) (a' k)) = _
    rw [(ha k).1, (ha' k).1]
    exact CNZero.v_ext _ _
      (show M halfQ (A (M (N (qI k.2.1)) (ψ k).re) (M (N (qI k.2.1)) (ψ' k).re))
          = M (N (qI k.2.1)) (M halfQ (A (ψ k).re (ψ' k).re)) by lib_ring)
      (show M halfQ (A (M (N (qI k.2.1)) (ψ k).im) (M (N (qI k.2.1)) (ψ' k).im))
          = M (N (qI k.2.1)) (M halfQ (A (ψ k).im (ψ' k).im)) by lib_ring)
      (show M halfQ (A (M (qI k.1) (ψ k).re) (M (qI k.1) (ψ' k).re)) = M (qI k.1) (M halfQ (A (ψ k).re (ψ' k).re))
        by lib_ring)
      (show M halfQ (A (M (qI k.1) (ψ k).im) (M (qI k.1) (ψ' k).im)) = M (qI k.1) (M halfQ (A (ψ k).im (ψ' k).im))
        by lib_ring)
      (show M halfQ (A ratR.zero ratR.zero) = ratR.zero by lib_ring)
      (show M halfQ (A ratR.zero ratR.zero) = ratR.zero by lib_ring)
  · show csc halfQ (cadd (ψ k) (ψ' k)) = cz
    rw [(ha k).2 hk, (ha' k).2 hk]
    exact ProjDiv.cx_ext (show M halfQ (A ratR.zero ratR.zero) = ratR.zero by lib_ring)
      (show M halfQ (A ratR.zero ratR.zero) = ratR.zero by lib_ring)

theorem kdot_sperp (k : K3) (s : Cx) : kdot k (sperp k s) = cz :=
  ProjDiv.cx_ext
    (show A (A (M (qI k.1) (M (N (qI k.2.1)) s.re)) (M (qI k.2.1) (M (qI k.1) s.re))) (M (qI k.2.2) ratR.zero)
        = ratR.zero by lib_ring)
    (show A (A (M (qI k.1) (M (N (qI k.2.1)) s.im)) (M (qI k.2.1) (M (qI k.1) s.im))) (M (qI k.2.2) ratR.zero)
        = ratR.zero by lib_ring)

/-- **The stretching term vanishes for real two-dimensional fields.** -/
theorem stretch_zero (R : Nat) (u : K3 → V) (ψ : K3 → Cx) (hu : TwoD u ψ)
    (hR : ∀ k, vconj (u k) = u (kneg k)) :
    lsumK (fun k => M (k2 k) (vdot (u k) (nonlin R u k))) (box R) = ratR.zero := by
  have e : ∀ k, M (k2 k) (vdot (u k) (nonlin R u k)) = M (k2q k) (vdot (nonlin R u k) (u k)) := by
    intro k
    cases Int.decEq k.2.2 0 with
    | isTrue h3 => rw [k2_plane k h3, DualQuad.vdot_comm]
    | isFalse h3 =>
      rw [hu.off k h3, DualQuad.vdot_vz_l, DualSum.vdot_vz]
      show M (k2 k) ratR.zero = M (k2q k) ratR.zero
      generalize k2 k = x
      generalize k2q k = y
      show M x ratR.zero = M y ratR.zero
      have e1 : M x ratR.zero = ratR.zero := by lib_ring
      have e2 : M y ratR.zero = ratR.zero := by lib_ring
      rw [e1, e2]
  rw [lsum_congr _ _ e (box R)]
  exact Enst2DOrth.enst_orth R u ψ hR (fun k => by rw [(hu k).1]; exact kdot_sperp k (ψ k)) (fun k => (hu k).1)

/-- **Two-dimensional enstrophy: one step raises it only through the residual.** -/
theorem enst2d_le (R : Nat) (ν h : Q) (hν : ratPos.nn ν) (hh : ratPos.nn h) (a a' : K3 → V) (ψ ψ' : K3 → Cx)
    (ha : TwoD a ψ) (ha' : TwoD a' ψ') (hR : ∀ k, vconj (mid a a' k) = mid a a' (kneg k)) :
    ratPos.nn (A (A (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R))
        (M (qI 2) (lsumK (fun k => M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R))))
      (N (lsumK (fun k => M (k2 k) (vnorm2 (a' k))) (box R)))) := by
  have t := CNEnstQ.enst_le R ν h hν hh a a'
  rw [stretch_zero R (mid a a') _ (mid_twoD a a' ψ ψ' ha ha') hR] at t
  revert t
  generalize lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R) = E
  generalize lsumK (fun k => M (k2 k) (vdot (mid a a' k) (cnRes R ν h a a' k))) (box R) = Rs
  generalize lsumK (fun k => M (k2 k) (vnorm2 (a' k))) (box R) = E'
  intro t
  exact PpLip.nn_eq (by lib_ring) t

end Enst2DStep

#print axioms Enst2DStep.k2_plane
#print axioms Enst2DStep.mid_twoD
#print axioms Enst2DStep.kdot_sperp
#print axioms Enst2DStep.stretch_zero
#print axioms Enst2DStep.enst2d_le

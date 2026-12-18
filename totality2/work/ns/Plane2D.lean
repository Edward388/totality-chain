/-
  ns/Plane2D.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, the form is kept by the projection): for a
  planar mode k = (k_1, k_2, 0) with |k|^2 nonzero and a complex 3-vector w with no vertical part (w_z = 0), the
  Leray projection of ns/GalerkinQ is of the two-dimensional form of ns/Triad2D:
      proj k w = sperp k psi,   psi = (-k_2 w_x + k_1 w_y) / |k|^2,
  since w - k (k . w)/|k|^2 has the parts ((k_2^2 w_x - k_1 k_2 w_y), (k_1^2 w_y - k_1 k_2 w_x), 0)/|k|^2. So the
  nonlinear term of a planar field (whose triad sums have no vertical part) stays of the form psi k-perp; this is
  the step that keeps the Crank--Nicolson scheme inside the two-dimensional class of ns/Enst2D.
    genX, genY, genZ   the ring identities of the three parts
    psiOf              the stream coefficient psi
    plane_proj         the statement
    plane_proj_box     the statement on box modes
  Lean 4 core plus ns/ProjDiv, ns/Triad2D, ns/CNZero. Proofs by hand.
-/
import ns.ProjDiv
import ns.Triad2D
import ns.CNZero

namespace Plane2D
open LibRat LibRing GalerkinQ CrossBasis ModeBesselZ Triad2D

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The horizontal x-part.** -/
theorem genX (a b c u1 u2 u3 ι : Q) (h : M (A (A (M a a) (M b b)) (M c c)) ι = ratR.one) (hc : c = ratR.zero) :
    A u1 (M (N ratR.one) (M a (M ι (A (A (M a u1) (M b u2)) (M c u3)))))
      = M (N b) (M ι (A (M (N b) u1) (M a u2))) := by
  rw [hc] at h ⊢
  calc A u1 (M (N ratR.one) (M a (M ι (A (A (M a u1) (M b u2)) (M ratR.zero u3)))))
      = A (M (N b) (M ι (A (M (N b) u1) (M a u2))))
          (M u1 (A ratR.one (N (M (A (A (M a a) (M b b)) (M ratR.zero ratR.zero)) ι)))) := by lib_ring
    _ = A (M (N b) (M ι (A (M (N b) u1) (M a u2)))) (M u1 (A ratR.one (N ratR.one))) := by rw [h]
    _ = M (N b) (M ι (A (M (N b) u1) (M a u2))) := by lib_ring

/-- **The horizontal y-part.** -/
theorem genY (a b c u1 u2 u3 ι : Q) (h : M (A (A (M a a) (M b b)) (M c c)) ι = ratR.one) (hc : c = ratR.zero) :
    A u2 (M (N ratR.one) (M b (M ι (A (A (M a u1) (M b u2)) (M c u3)))))
      = M a (M ι (A (M (N b) u1) (M a u2))) := by
  rw [hc] at h ⊢
  calc A u2 (M (N ratR.one) (M b (M ι (A (A (M a u1) (M b u2)) (M ratR.zero u3)))))
      = A (M a (M ι (A (M (N b) u1) (M a u2))))
          (M u2 (A ratR.one (N (M (A (A (M a a) (M b b)) (M ratR.zero ratR.zero)) ι)))) := by lib_ring
    _ = A (M a (M ι (A (M (N b) u1) (M a u2)))) (M u2 (A ratR.one (N ratR.one))) := by rw [h]
    _ = M a (M ι (A (M (N b) u1) (M a u2))) := by lib_ring

/-- **The vertical part.** -/
theorem genZ (a b c u1 u2 u3 ι : Q) (hc : c = ratR.zero) (h3 : u3 = ratR.zero) :
    A u3 (M (N ratR.one) (M c (M ι (A (A (M a u1) (M b u2)) (M c u3))))) = ratR.zero := by
  rw [hc, h3]
  lib_ring

/-- The stream coefficient psi = (-k_2 w_x + k_1 w_y)/|k|^2. -/
def psiOf (k : K3) (w : V) : Cx :=
  csc (invQ (k2 k)) (cadd (csc (negQ (qI k.2.1)) w.x) (csc (qI k.1) w.y))

/-- **The projection of a horizontal vector at a planar mode is of the two-dimensional form.** -/
theorem plane_proj (k : K3) (w : V) (hk : dot3 k k ≠ 0) (h3 : k.2.2 = 0) (hz : w.z = cz) :
    proj k w = sperp k (psiOf k w) := by
  have hX := ProjDiv.hX k hk
  have hc : qI k.2.2 = ratR.zero := by
    rw [h3]
    rfl
  have zr : w.z.re = ratR.zero := by rw [hz]; rfl
  have zi : w.z.im = ratR.zero := by rw [hz]; rfl
  exact CNZero.v_ext _ _
    (genX _ _ _ w.x.re w.y.re w.z.re _ hX hc) (genX _ _ _ w.x.im w.y.im w.z.im _ hX hc)
    (genY _ _ _ w.x.re w.y.re w.z.re _ hX hc) (genY _ _ _ w.x.im w.y.im w.z.im _ hX hc)
    (genZ (qI k.1) (qI k.2.1) _ w.x.re w.y.re w.z.re (invQ (k2 k)) hc zr)
    (genZ (qI k.1) (qI k.2.1) _ w.x.im w.y.im w.z.im (invQ (k2 k)) hc zi)

theorem plane_proj_box (R : Nat) (k : K3) (hb : inBox R k = true) (w : V) (h3 : k.2.2 = 0) (hz : w.z = cz) :
    proj k w = sperp k (psiOf k w) :=
  plane_proj k w (HalfBasis.k_nz R k hb) h3 hz

end Plane2D

#print axioms Plane2D.genX
#print axioms Plane2D.genY
#print axioms Plane2D.genZ
#print axioms Plane2D.plane_proj
#print axioms Plane2D.plane_proj_box

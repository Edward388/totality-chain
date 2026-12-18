/-
  ns/Enst2DOrth.lean — T37 goal G795cnB2-c (two-dimensional enstrophy, the nonlinear term): for a real
  (u(-k) = conj u(k)), divergence-free field of the two-dimensional form u_k = psi_k (-k_2, k_1, 0), the Galerkin
  nonlinearity does no work against the |k|^2-weighted field:
      sum over k in box R of |k|^2 vdot (nonlin R u k) (u k) = 0       (|k|^2 = k_1^2 + k_2^2, ns/Triad2D.k2q).
  The enstrophy analogue of ns/NonlinOrth.nonlin_orth: ns/TriVdot.nonlin_dot per mode, the weight is even
  (k2q_neg), and the weighted triad sum vanishes (ns/Enst2D.enst_tri_zero with the delta property of the box,
  ns/BoxDelta.box_hd).
    k2q_neg        |-k|^2 = |k|^2
    enst_orth      the statement
  Lean 4 core plus ns/Enst2D, ns/NonlinOrth. Proofs by hand.
-/
import ns.Enst2D
import ns.NonlinOrth

namespace Enst2DOrth
open LibRat LibRing GalerkinQ FlatV Triad TriVdot TriZero BoxDelta Triad2D Enst2D

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem k2q_neg (k : K3) : k2q (kneg k) = k2q k := by
  show A (M (qI (-k.1)) (qI (-k.1))) (M (qI (-k.2.1)) (qI (-k.2.1))) = A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))
  rw [qI_neg, qI_neg]
  show A (M (N (qI k.1)) (N (qI k.1))) (M (N (qI k.2.1)) (N (qI k.2.1))) = A (M (qI k.1) (qI k.1)) (M (qI k.2.1) (qI k.2.1))
  lib_ring

/-- **Two-dimensional enstrophy: the nonlinear term does no work against |k|^2 u.** -/
theorem enst_orth (R : Nat) (u : K3 → V) (ψ : K3 → Cx) (hR : ∀ k, vconj (u k) = u (kneg k))
    (hdiv : ∀ k, kdot k (u k) = cz) (hu : ∀ k, u k = sperp k (ψ k)) :
    lsumK (fun k => M (k2q k) (vdot (nonlin R u k) (u k))) (box R) = ratR.zero := by
  have e1 : ∀ k, M (k2q k) (vdot (nonlin R u k) (u k))
      = N (M (k2q (kneg k)) (lsumK (fun p => term R u k p) (box R))) := by
    intro k
    rw [nonlin_dot R u k (hdiv k), k2q_neg k]
    generalize k2q k = c
    generalize lsumK (term R u k) (box R) = X
    lib_ring
  rw [lsum_congr _ _ e1 (box R),
    NonlinOrth.lsum_neg (fun k => M (k2q (kneg k)) (lsumK (fun p => term R u k p) (box R))) (box R),
    enst_tri_zero R (box R) u ψ (box_hd R) hR hdiv hu]
  lib_ring

end Enst2DOrth

#print axioms Enst2DOrth.k2q_neg
#print axioms Enst2DOrth.enst_orth

/-
  ns/NonlinOrth.lean — T37 goal NS-CN1c-8c1 (energy orthogonality of the 3D Galerkin nonlinearity): for a real
  (u(-k) = conj u(k)) and divergence-free (k . u(k) = 0) field, the Galerkin nonlinearity of ns/GalerkinQ does no
  work on the truncation:
    sum over k in box R of vdot (nonlin R u k) (u k) = 0.
  Assembly: ns/TriVdot.nonlin_dot (one mode), ns/TriZero.tri_sum_zero (the triad sum), ns/BoxDelta.box_hd.
    lsum_neg       the sum of negatives
    nonlin_orth    the statement
  Lean 4 core plus ns/BoxDelta. Proofs by hand.
-/
import ns.BoxDelta

namespace NonlinOrth
open LibRat LibRing GalerkinQ FlatV TriVdot TriZero BoxDelta

local notation "A" => ratR.add
local notation "N" => ratR.neg

theorem lsum_neg (f : K3 → Q) : ∀ l : List K3, lsumK (fun k => N (f k)) l = N (lsumK f l)
  | [] => by
    show ratR.zero = N ratR.zero
    lib_ring
  | k :: l => by
    show A (N (f k)) (lsumK (fun k => N (f k)) l) = N (A (f k) (lsumK f l))
    rw [lsum_neg f l]
    lib_ring

/-- **The Galerkin nonlinearity does no work.** -/
theorem nonlin_orth (R : Nat) (u : K3 → V) (hR : ∀ k, vconj (u k) = u (kneg k))
    (hdiv : ∀ k, kdot k (u k) = cz) :
    lsumK (fun k => vdot (nonlin R u k) (u k)) (box R) = ratR.zero := by
  rw [lsum_congr (fun k => vdot (nonlin R u k) (u k)) (fun k => N (lsumK (term R u k) (box R)))
    (fun k => nonlin_dot R u k (hdiv k)) (box R)]
  rw [lsum_neg (fun k => lsumK (term R u k) (box R)) (box R)]
  have h := tri_sum_zero R (box R) u (box_hd R) hR hdiv
  have e : lsumK (fun k => lsumK (term R u k) (box R)) (box R)
      = lsumK (fun k => lsumK (fun p => term R u k p) (box R)) (box R) := rfl
  rw [e, h]
  lib_ring

end NonlinOrth

#print axioms NonlinOrth.lsum_neg
#print axioms NonlinOrth.nonlin_orth

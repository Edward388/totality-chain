/-
  ns/Commutator.lean — T37 cycle 88: the triad commutator gain.

  Lean 4 core plus NSChain (Cone, Le), ns/TriadBound (le_mul_both) and lib/RingTac. For p, q ∈ R³ and the
  third wave vector r = −(p + q) of the triad, in every ordered commutative ring,
      |p|² − |q|² = (q − p)·r,        (|p|² − |q|²)² ≤ |r|² · (2|p|² + 2|q|²).
  The enstrophy-weight difference across a triad costs one factor |r| instead of |p|²: the commutator
  structure behind the H^s local theory (the low mode r carries the extra derivative).
  Coordinates are written out (the normaliser reads ring expressions, not structure projections).
-/
import ns.TriadBound
import lib.RingTac

namespace Commutator
open DetChain NSChain LibRing

section Ring
variable {R : Type} (K : CRing R)

def d3 (a1 a2 a3 b1 b2 b3 : R) : R := K.add (K.add (K.mul a1 b1) (K.mul a2 b2)) (K.mul a3 b3)

theorem d3_nn (P : Cone K) (a1 a2 a3 : R) : P.nn (d3 K a1 a2 a3 a1 a2 a3) := by
  unfold d3; exact P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _)

theorem diff_eq (p1 p2 p3 q1 q2 q3 : R) :
    sub K (d3 K p1 p2 p3 p1 p2 p3) (d3 K q1 q2 q3 q1 q2 q3)
      = d3 K (sub K q1 p1) (sub K q2 p2) (sub K q3 p3)
          (K.neg (K.add p1 q1)) (K.neg (K.add p2 q2)) (K.neg (K.add p3 q3)) := by
  unfold d3; lib_ring

/-- Cauchy–Schwarz in coordinates (from CFKernel's Lagrange identity, restated). -/
theorem cs3 (P : Cone K) (a1 a2 a3 b1 b2 b3 : R) :
    Le K P (K.mul (d3 K a1 a2 a3 b1 b2 b3) (d3 K a1 a2 a3 b1 b2 b3))
      (K.mul (d3 K a1 a2 a3 a1 a2 a3) (d3 K b1 b2 b3 b1 b2 b3)) :=
  ⟨K.add (K.add (K.mul (sub K (K.mul a2 b3) (K.mul a3 b2)) (sub K (K.mul a2 b3) (K.mul a3 b2)))
      (K.mul (sub K (K.mul a3 b1) (K.mul a1 b3)) (sub K (K.mul a3 b1) (K.mul a1 b3))))
      (K.mul (sub K (K.mul a1 b2) (K.mul a2 b1)) (sub K (K.mul a1 b2) (K.mul a2 b1))),
    P.nn_add _ _ (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _)) (P.nn_sq _),
    by unfold d3; lib_ring⟩

/-- **Commutator bound** across a triad. -/
theorem comm_bound (P : Cone K) (p1 p2 p3 q1 q2 q3 : R) :
    Le K P (K.mul (sub K (d3 K p1 p2 p3 p1 p2 p3) (d3 K q1 q2 q3 q1 q2 q3))
              (sub K (d3 K p1 p2 p3 p1 p2 p3) (d3 K q1 q2 q3 q1 q2 q3)))
      (K.mul (d3 K (K.neg (K.add p1 q1)) (K.neg (K.add p2 q2)) (K.neg (K.add p3 q3))
                   (K.neg (K.add p1 q1)) (K.neg (K.add p2 q2)) (K.neg (K.add p3 q3)))
        (K.add (K.add (d3 K p1 p2 p3 p1 p2 p3) (d3 K p1 p2 p3 p1 p2 p3))
               (K.add (d3 K q1 q2 q3 q1 q2 q3) (d3 K q1 q2 q3 q1 q2 q3)))) := by
  rw [diff_eq K]
  refine le_trans' K P _ _ _ (cs3 K P _ _ _ _ _ _) ?_
  rw [K.mul_comm (d3 K (sub K q1 p1) (sub K q2 p2) (sub K q3 p3) (sub K q1 p1) (sub K q2 p2) (sub K q3 p3))]
  have pl : Le K P (d3 K (sub K q1 p1) (sub K q2 p2) (sub K q3 p3) (sub K q1 p1) (sub K q2 p2) (sub K q3 p3))
      (K.add (K.add (d3 K p1 p2 p3 p1 p2 p3) (d3 K p1 p2 p3 p1 p2 p3))
             (K.add (d3 K q1 q2 q3 q1 q2 q3) (d3 K q1 q2 q3 q1 q2 q3))) :=
    ⟨d3 K (K.add p1 q1) (K.add p2 q2) (K.add p3 q3) (K.add p1 q1) (K.add p2 q2) (K.add p3 q3),
      d3_nn K P _ _ _, by unfold d3; lib_ring⟩
  exact TriadBound.le_mul_both K P _ _ _ _ (d3_nn K P _ _ _)
    (P.nn_add _ _ (P.nn_add _ _ (d3_nn K P _ _ _) (d3_nn K P _ _ _)) (P.nn_add _ _ (d3_nn K P _ _ _) (d3_nn K P _ _ _)))
    (le_refl' K P _) pl

end Ring

end Commutator

#print axioms Commutator.d3_nn
#print axioms Commutator.diff_eq
#print axioms Commutator.cs3
#print axioms Commutator.comm_bound

/-
  hodge/AffGrp.lean — HODGE goal HC-T1d-2c-7b-5a (regrouping the affine combinations of hodge/P1OctMap): the map of a
  product simplex projects to a vertex list with repetitions (a staircase chain visits each vertex of a factor several
  times), and the affine combination a0 + sum t_b (a_(b+1) - a0) over such a list is the combination over the list
  without repetitions with the weights of repeated vertices added:
    lead_g, lead_q   a leading repetition of a0 drops out: affG a0 (a0 :: as) (x :: t) = affG a0 as t
    dup_g, dup_q     two equal neighbours merge: affG a0 (a :: a :: as) (x :: y :: t) = affG a0 (a :: as) ((x + y) :: t)
  (G: Gaussian rationals, q: rationals). These turn the projections of a staircase chain into the factor simplex with
  grouped weights: the step Stair of the onto clause of the product triangulation.
  Lean 4 core plus hodge/P1OctMap, lib/RingTac. Proofs by hand.
-/
import hodge.P1OctMap
import lib.RingTac

namespace AffGrp
open Open.HodgeF LibRat Open.RQ LibRing P1Oct P1OctMap

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem lead_q (a0 : Q) (as : List Q) (x : Q) (t : List Q) : affQ a0 (a0 :: as) (x :: t) = affQ a0 as t := by
  show A (M x (A a0 (N a0))) (affQ a0 as t) = affQ a0 as t
  generalize affQ a0 as t = w
  lib_ring

theorem dup_q (a0 a : Q) (as : List Q) (x y : Q) (t : List Q) :
    affQ a0 (a :: a :: as) (x :: y :: t) = affQ a0 (a :: as) (addQ x y :: t) := by
  show A (M x (A a (N a0))) (A (M y (A a (N a0))) (affQ a0 as t)) = A (M (A x y) (A a (N a0))) (affQ a0 as t)
  generalize affQ a0 as t = w
  lib_ring

theorem lead_g (a0 : GQ) (as : List GQ) (x : Q) (t : List Q) : affG a0 (a0 :: as) (x :: t) = affG a0 as t := by
  show gadd (gscale x (gsub a0 a0)) (affG a0 as t) = affG a0 as t
  generalize affG a0 as t = w
  cases a0 with
  | mk u v =>
    cases w with
    | mk w1 w2 =>
      show (A (M x (A u (N u))) w1, A (M x (A v (N v))) w2) = (w1, w2)
      have e1 : A (M x (A u (N u))) w1 = w1 := by lib_ring
      have e2 : A (M x (A v (N v))) w2 = w2 := by lib_ring
      rw [e1, e2]

theorem dup_g (a0 a : GQ) (as : List GQ) (x y : Q) (t : List Q) :
    affG a0 (a :: a :: as) (x :: y :: t) = affG a0 (a :: as) (addQ x y :: t) := by
  show gadd (gscale x (gsub a a0)) (gadd (gscale y (gsub a a0)) (affG a0 as t))
    = gadd (gscale (addQ x y) (gsub a a0)) (affG a0 as t)
  generalize affG a0 as t = w
  cases a0 with
  | mk u v =>
    cases a with
    | mk p q =>
      cases w with
      | mk w1 w2 =>
        show (A (M x (A p (N u))) (A (M y (A p (N u))) w1), A (M x (A q (N v))) (A (M y (A q (N v))) w2))
          = (A (M (A x y) (A p (N u))) w1, A (M (A x y) (A q (N v))) w2)
        have e1 : A (M x (A p (N u))) (A (M y (A p (N u))) w1) = A (M (A x y) (A p (N u))) w1 := by lib_ring
        have e2 : A (M x (A q (N v))) (A (M y (A q (N v))) w2) = A (M (A x y) (A q (N v))) w2 := by lib_ring
        rw [e1, e2]

end AffGrp

#print axioms AffGrp.lead_q
#print axioms AffGrp.dup_q
#print axioms AffGrp.lead_g
#print axioms AffGrp.dup_g

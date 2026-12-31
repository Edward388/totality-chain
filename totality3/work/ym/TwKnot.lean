/-
  ym/TwKnot — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 76): the path of the constant mode with knots.
  The time is cut into pieces of n steps, t = 1/n; on the piece j the path q is its chord with the step δ_j = t (q at the end − q at the start) plus a fast
  part which vanishes at the two knots.
    app      Σ_{i<a+m} r_i = Σ_{i<a} r_i + Σ_{i<m} r_{a+i}
    knot     **the energy of the path = Σ_j (energy of the fast part on the piece j) + Σ_j n δ_j²**: the pieces do not mix, and fast and slow do not mix
    crs      n δ_j² = t (the difference of the knots)²: the knots form a chain of the same kind with the coupling t
    slope    **δ_j² ≤ t × the energy of the path on the piece j**: with knots at the distance n a step of the slow part is smaller by the factor t than
             the energy of a piece
    low      the energy of the path is at least that of the knots
  This is the first step of the plan to keep only the slow part as background and to integrate the fast part together with the modes.  The coupling of the
  fast part to the modes is not treated here.  One component; for three components the identities add up.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwAvgd

namespace TwKnot

open YMChain QBinom UVRec GaussLoss
open SU2Char (cN)
open TwLog (Hr)
open TwBrid (fl sp split)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the time of the knot j -/
def ps (n : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => ps n j + n
/-- the path on the piece j -/
def sg (q : Nat → R) (n j : Nat) (i : Nat) : R := q (ps n j + i)
/-- the step of the chord -/
def dl (q : Nat → R) (t : R) (n j : Nat) : R := K.mul t (K.add (sg q n j n) (K.neg (sg q n j 0)))
/-- the energy of the fast part on the piece j -/
def fs (q : Nat → R) (t : R) (n j : Nat) : R := Hr K (sp K (fl K (sg q n j) (dl K q t n j))) n

theorem app (r : Nat → R) (a : Nat) : ∀ m, Hr K r (a + m) = K.add (Hr K r a) (Hr K (fun i => r (a + i)) m)
  | 0 => by
    show Hr K r a = K.add (Hr K r a) K.zero
    lib_ring
  | m + 1 => by
    show K.add (Hr K r (a + m)) (r (a + m)) = K.add (Hr K r a) (K.add (Hr K (fun i => r (a + i)) m) (r (a + m)))
    rw [app r a m]
    generalize Hr K r a = x
    generalize Hr K (fun i => r (a + i)) m = y
    lib_ring

theorem pc (q : Nat → R) (t : R) (n j : Nat) (ht : K.mul (cN K n) t = K.one) :
    Hr K (sp K (sg q n j)) n = K.add (fs K q t n j) (K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j))) :=
  split K (sg q n j) (dl K q t n j) t n ht rfl

/-- **the split with knots** -/
theorem knot (q : Nat → R) (t : R) (n : Nat) (ht : K.mul (cN K n) t = K.one) : ∀ J, Hr K (sp K q) (ps n J) =
    K.add (Hr K (fs K q t n) J) (Hr K (fun j => K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j))) J)
  | 0 => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | J + 1 => by
    have p : Hr K (fun i => sp K q (ps n J + i)) n = _ := pc K q t n J ht
    show Hr K (sp K q) (ps n J + n) = K.add (K.add (Hr K (fs K q t n) J) (fs K q t n J))
      (K.add (Hr K (fun j => K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j))) J) (K.mul (cN K n) (K.mul (dl K q t n J) (dl K q t n J))))
    rw [app, knot q t n ht J, p]
    generalize Hr K (fs K q t n) J = a
    generalize fs K q t n J = b
    generalize Hr K (fun j => K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j))) J = c
    generalize K.mul (cN K n) (K.mul (dl K q t n J) (dl K q t n J)) = d
    lib_ring

/-- **the chain of the knots** -/
theorem crs (q : Nat → R) (t : R) (n j : Nat) (ht : K.mul (cN K n) t = K.one) : K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j)) =
    K.mul t (K.mul (K.add (sg q n j n) (K.neg (sg q n j 0))) (K.add (sg q n j n) (K.neg (sg q n j 0)))) := by
  unfold dl
  generalize K.add (sg q n j n) (K.neg (sg q n j 0)) = u
  have e : K.mul (cN K n) (K.mul (K.mul t u) (K.mul t u)) = K.mul (K.mul (cN K n) t) (K.mul t (K.mul u u)) := by
    generalize cN K n = c
    lib_ring
  rw [e, ht]
  exact K.one_mul _

theorem hn (r : Nat → R) (r0 : ∀ i, O.le K.zero (r i)) : ∀ m, O.le K.zero (Hr K r m)
  | 0 => O.le_refl _
  | m + 1 => nn_add K O _ _ (hn r r0 m) (r0 m)

theorem fsn (q : Nat → R) (t : R) (n j : Nat) : O.le K.zero (fs K q t n j) := hn K O _ (fun _ => TwistGap.sq0 K O _) n

/-- **the steps of the slow part are small** -/
theorem slope (q : Nat → R) (t : R) (n j : Nat) (ht : K.mul (cN K n) t = K.one) (t0 : O.le K.zero t) :
    O.le (K.mul (dl K q t n j) (dl K q t n j)) (K.mul t (Hr K (sp K (sg q n j)) n)) := by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ t0 (fsn K O q t n j)) ?_
  rw [pc K q t n j ht]
  generalize fs K q t n j = f
  generalize K.mul (dl K q t n j) (dl K q t n j) = d
  have e : K.mul t (K.add f (K.mul (cN K n) d)) = K.add (K.mul t f) (K.mul (K.mul (cN K n) t) d) := by
    generalize cN K n = c
    lib_ring
  rw [e, ht]
  lib_ring

/-- **the knots have at most the energy of the path** -/
theorem low (q : Nat → R) (t : R) (n J : Nat) (ht : K.mul (cN K n) t = K.one) :
    O.le (Hr K (fun j => K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j))) J) (Hr K (sp K q) (ps n J)) := by
  refine of_cert K O _ _ _ (hn K O _ (fsn K O q t n) J) ?_
  rw [knot K q t n ht J]
  generalize Hr K (fs K q t n) J = a
  generalize Hr K (fun j => K.mul (cN K n) (K.mul (dl K q t n j) (dl K q t n j))) J = c
  lib_ring

end TwKnot
#print axioms TwKnot.app
#print axioms TwKnot.pc
#print axioms TwKnot.knot
#print axioms TwKnot.crs
#print axioms TwKnot.hn
#print axioms TwKnot.fsn
#print axioms TwKnot.slope
#print axioms TwKnot.low

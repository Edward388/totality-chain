/-
  ym/TwTurn — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 23): one step of a mode between two different flat
  backgrounds, in fixed coordinates.
  t is transverse for d, u is transverse for d + e, k is the gauge field, m = |d|², w the inverse of m, D = Σ d̄ (t − u).
    fib      |y − d k|² + w |Σ d̄ y|² = |y|² + m |w Σ d̄ y − k|² for every y
    turn     **|t − u − d k|² + w |Σ ē u|² = |t − u|² + m |w D − k|²**
    lo, hi   **after the shift of k the step lies between |t − u|² − w |e|² |u|² and |t − u|²**
  So no rotation between the two transverse planes is needed: both are kept inside the same space of three components, and the error is of second order in
  e, with the ratio w |e|² which ym/TwSumW sums over the modes.  The chain of such steps with the condition that each field is transverse for its own
  background is not compared with a chain without condition here.
  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwDrift

namespace TwTurn

open YMChain QBinom UVRec GaussLoss GaussSum
open TwMode (Cx cm ca cn cc cq cxe dv ma tim)
open TwFour (rs)
open TwCurl (mo)
open TwSlice (md dv1 ca6 dec)
open TwDrift (cq_nn ma_nn dv_b dv_s cq_rs)

variable {R : Type} (K : DetChain.CRing R)

theorem lk (d y c k : Cx R) (t : Cx R) (h : y = ca K t (cm K d c)) : ca K y (cm K (mo K) (cm K d k)) = ca K t (cm K d (ca K c (cm K (mo K) k))) := by
  rw [h]
  cases d
  cases c
  cases k
  cases t
  apply cxe
  · dsimp only [ca, cm, mo]
    lib_ring
  · dsimp only [ca, cm, mo]
    lib_ring

section
variable (d1 d2 d3 : Cx R) (w : R) (hw : K.mul (ma K d1 d2 d3) w = K.one)

include hw in
/-- **the square after the gauge field is completed** -/
theorem fib (y1 y2 y3 k : Cx R) :
    K.add (ma K (ca K y1 (cm K (mo K) (cm K d1 k))) (ca K y2 (cm K (mo K) (cm K d2 k))) (ca K y3 (cm K (mo K) (cm K d3 k)))) (K.mul w (cq K (dv K d1 d2 d3 y1 y2 y3))) =
    K.add (ma K y1 y2 y3) (K.mul (ma K d1 d2 d3) (cq K (ca K (rs K w (dv K d1 d2 d3 y1 y2 y3)) (cm K (mo K) k)))) := by
  obtain ⟨t1, t2, t3, c, z, h1, h2, h3, hc⟩ := dec K d1 d2 d3 w hw y1 y2 y3
  have a := tim K d1 d2 d3 t1 t2 t3 c z
  rw [← h1, ← h2, ← h3] at a
  have g : K.mul (ma K d1 d2 d3) (cq K c) = K.mul w (cq K (dv K d1 d2 d3 y1 y2 y3)) := by
    rw [hc, cq_rs]
    revert hw
    generalize ma K d1 d2 d3 = m
    generalize cq K (dv K d1 d2 d3 y1 y2 y3) = q
    intro hw
    have e : K.mul m (K.mul (K.mul w w) q) = K.mul (K.mul m w) (K.mul w q) := by lib_ring
    rw [e, hw]
    lib_ring
  rw [lk K d1 y1 c k t1 h1, lk K d2 y2 c k t2 h2, lk K d3 y3 c k t3 h3, tim K d1 d2 d3 t1 t2 t3 _ z, a, g, ← hc]
  generalize ma K t1 t2 t3 = x
  generalize K.mul (ma K d1 d2 d3) (cq K (ca K c (cm K (mo K) k))) = y
  generalize K.mul w (cq K (dv K d1 d2 d3 y1 y2 y3)) = q
  lib_ring

variable (e1 e2 e3 t1 t2 t3 u1 u2 u3 : Cx R) (ht : dv K d1 d2 d3 t1 t2 t3 = ⟨K.zero, K.zero⟩)
  (hu : dv K (ca K d1 e1) (ca K d2 e2) (ca K d3 e3) u1 u2 u3 = ⟨K.zero, K.zero⟩)

/-- t − u -/
def df (t u : Cx R) : Cx R := ca K t (cm K (mo K) u)

theorem opp (x y : Cx R) (h : ca K x y = ⟨K.zero, K.zero⟩) : x = cn K y := by
  have e : x = ca K (ca K x y) (cn K y) := by
    cases x
    cases y
    apply cxe
    · dsimp only [ca, cn]
      lib_ring
    · dsimp only [ca, cn]
      lib_ring
  rw [e, h]
  cases y
  apply cxe
  · dsimp only [ca, cn]
    lib_ring
  · dsimp only [ca, cn]
    lib_ring

include ht hu in
/-- the divergence of the difference comes from the change of the background only -/
theorem dv_u : dv K d1 d2 d3 (df K t1 u1) (df K t2 u2) (df K t3 u3) = dv K e1 e2 e3 u1 u2 u3 := by
  have a : dv K d1 d2 d3 (df K t1 u1) (df K t2 u2) (df K t3 u3) = ca K (dv K d1 d2 d3 t1 t2 t3) (cm K (mo K) (dv K d1 d2 d3 u1 u2 u3)) := by
    unfold dv df
    rw [dv1, dv1, dv1, ca6]
  have b := hu
  rw [dv_s] at b
  rw [a, ht, opp K _ _ b]
  generalize dv K e1 e2 e3 u1 u2 u3 = x
  cases x
  apply cxe
  · dsimp only [ca, cm, cn, mo]
    lib_ring
  · dsimp only [ca, cm, cn, mo]
    lib_ring

/-- the shifted gauge field, w D − k -/
def sk (k : Cx R) : Cx R := ca K (rs K w (dv K d1 d2 d3 (df K t1 u1) (df K t2 u2) (df K t3 u3))) (cm K (mo K) k)

include hw ht hu in
/-- **one step between two backgrounds** -/
theorem turn (k : Cx R) : K.add (ma K (md K d1 k t1 u1) (md K d2 k t2 u2) (md K d3 k t3 u3)) (K.mul w (cq K (dv K e1 e2 e3 u1 u2 u3))) =
    K.add (ma K (df K t1 u1) (df K t2 u2) (df K t3 u3)) (K.mul (ma K d1 d2 d3) (cq K (sk K d1 d2 d3 w t1 t2 t3 u1 u2 u3 k))) := by
  have p := fib K d1 d2 d3 w hw (df K t1 u1) (df K t2 u2) (df K t3 u3) k
  rw [dv_u K d1 d2 d3 e1 e2 e3 t1 t2 t3 u1 u2 u3 ht hu] at p
  unfold sk
  rw [dv_u K d1 d2 d3 e1 e2 e3 t1 t2 t3 u1 u2 u3 ht hu]
  exact p

variable (O : ORing K) (w0 : O.le K.zero w)

include hw ht hu w0 in
/-- **from above** -/
theorem hi (k : Cx R) : O.le (ma K (md K d1 k t1 u1) (md K d2 k t2 u2) (md K d3 k t3 u3))
    (K.add (ma K (df K t1 u1) (df K t2 u2) (df K t3 u3)) (K.mul (ma K d1 d2 d3) (cq K (sk K d1 d2 d3 w t1 t2 t3 u1 u2 u3 k)))) := by
  rw [← turn K d1 d2 d3 w hw e1 e2 e3 t1 t2 t3 u1 u2 u3 ht hu k]
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ w0 (cq_nn K O (dv K e1 e2 e3 u1 u2 u3))) (by lib_ring)

include hw ht hu w0 in
/-- **from below** -/
theorem lo (k : Cx R) : O.le (K.add (ma K (df K t1 u1) (df K t2 u2) (df K t3 u3)) (K.mul (ma K d1 d2 d3) (cq K (sk K d1 d2 d3 w t1 t2 t3 u1 u2 u3 k))))
    (K.add (ma K (md K d1 k t1 u1) (md K d2 k t2 u2) (md K d3 k t3 u3)) (K.mul (K.mul w (ma K e1 e2 e3)) (ma K u1 u2 u3))) := by
  rw [← turn K d1 d2 d3 w hw e1 e2 e3 t1 t2 t3 u1 u2 u3 ht hu k]
  have b := dv_b K O e1 e2 e3 u1 u2 u3
  revert b
  generalize cq K (dv K e1 e2 e3 u1 u2 u3) = q
  generalize ma K e1 e2 e3 = n
  generalize ma K u1 u2 u3 = y
  generalize ma K (md K d1 k t1 u1) (md K d2 k t2 u2) (md K d3 k t3 u3) = x
  intro b
  exact of_cert K O _ _ _ (O.mul_nonneg _ _ w0 (to_sub K O _ _ b)) (by lib_ring)
end

end TwTurn
#print axioms TwTurn.lk
#print axioms TwTurn.fib
#print axioms TwTurn.opp
#print axioms TwTurn.dv_u
#print axioms TwTurn.turn
#print axioms TwTurn.hi
#print axioms TwTurn.lo

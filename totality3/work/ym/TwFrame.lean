/-
  ym/TwFrame — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route d, part 43): two polarisations carried along a background
  which moves.
  n and n' are unit vectors, the directions of a mode at two times, s = n + n', q (1 + n·n') = 1, and S x = x − q (x·s) s is the reflection which takes n
  to −n'.  A polarisation f across n is carried to S f.
    pres     **(S x)·(S y) = x·y**
    per      f·n = 0 gives (S f)·n' = 0
    ov       **f·(S f) = f·f − q (f·n')²** for f·n = 0
    lnk      (f·S f)² ≥ 1 − 2 q (f·n')² for |f| = 1: the square of the link of ym/TwNet with δ = 2 q (f·n')²
    full     **if f_1, f_2, n resolve every vector, (x·f_1)² + (x·f_2)² + (x·n)² = x·x, then so do S f_1, S f_2, n'**
    trace    then (x·f_1)² + (x·f_2)² = x·x − (x·n)²: the sum over the polarisations of ym/TwAng, whatever the frame is
  The first frame is a hypothesis.  That the determinant of the two polarisations together is at most the product of the two determinants is not proved
  here.  Over every (ordered) commutative ring.  Lean 4 core only, no axioms.
-/
import ym.TwPhas

namespace TwFrame

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R)

/-- the inner product -/
def dot (x y : R × R × R) : R := K.add (K.mul x.1 y.1) (K.add (K.mul x.2.1 y.2.1) (K.mul x.2.2 y.2.2))
def add (x y : R × R × R) : R × R × R := (K.add x.1 y.1, K.add x.2.1 y.2.1, K.add x.2.2 y.2.2)
/-- the reflection -/
def rf (q : R) (s x : R × R × R) : R × R × R :=
  (K.add x.1 (K.neg (K.mul (K.mul q (dot K x s)) s.1)), K.add x.2.1 (K.neg (K.mul (K.mul q (dot K x s)) s.2.1)), K.add x.2.2 (K.neg (K.mul (K.mul q (dot K x s)) s.2.2)))

theorem dc (x y : R × R × R) : dot K x y = dot K y x := by
  unfold dot
  lib_ring

theorem dot_add (x y z : R × R × R) : dot K x (add K y z) = K.add (dot K x y) (dot K x z) := by
  show K.add (K.mul x.1 (K.add y.1 z.1)) (K.add (K.mul x.2.1 (K.add y.2.1 z.2.1)) (K.mul x.2.2 (K.add y.2.2 z.2.2))) = _
  unfold dot
  lib_ring

theorem dot_rf (q : R) (s x y : R × R × R) : dot K (rf K q s x) y = K.add (dot K x y) (K.neg (K.mul (K.mul q (dot K x s)) (dot K s y))) := by
  show K.add (K.mul (K.add x.1 (K.neg (K.mul (K.mul q (dot K x s)) s.1))) y.1) (K.add (K.mul (K.add x.2.1 (K.neg (K.mul (K.mul q (dot K x s)) s.2.1))) y.2.1)
    (K.mul (K.add x.2.2 (K.neg (K.mul (K.mul q (dot K x s)) s.2.2))) y.2.2)) = _
  generalize K.mul q (dot K x s) = c
  unfold dot
  lib_ring

variable (n n' : R × R × R) (q : R) (n1 : dot K n n = K.one) (n1' : dot K n' n' = K.one) (hq : K.mul q (K.add K.one (dot K n n')) = K.one)

/-- the carried vector -/
def S (x : R × R × R) : R × R × R := rf K q (add K n n') x

theorem dS (x y : R × R × R) : dot K (S K n n' q x) y = K.add (dot K x y) (K.neg (K.mul (K.mul q (K.add (dot K x n) (dot K x n'))) (K.add (dot K y n) (dot K y n')))) := by
  unfold S
  rw [dot_rf, dot_add, dc K (add K n n') y, dot_add]

theorem sym (x y : R × R × R) : dot K x (S K n n' q y) = dot K (S K n n' q x) y := by
  rw [dc K x, dS, dS, dc K y x]
  lib_ring

include n1 hq in
theorem Sn (x : R × R × R) : dot K (S K n n' q x) n = K.neg (dot K x n') := by
  rw [dS, n1]
  have e : K.mul (K.mul q (K.add (dot K x n) (dot K x n'))) (K.add K.one (dot K n n')) = K.mul (K.mul q (K.add K.one (dot K n n'))) (K.add (dot K x n) (dot K x n')) := by lib_ring
  rw [e, hq]
  lib_ring

include n1' hq in
theorem Sn' (x : R × R × R) : dot K (S K n n' q x) n' = K.neg (dot K x n) := by
  rw [dS, n1', dc K n' n]
  have e : K.mul (K.mul q (K.add (dot K x n) (dot K x n'))) (K.add (dot K n n') K.one) = K.mul (K.mul q (K.add K.one (dot K n n'))) (K.add (dot K x n) (dot K x n')) := by lib_ring
  rw [e, hq]
  lib_ring

include n1 n1' hq in
/-- **inner products are kept** -/
theorem pres (x y : R × R × R) : dot K (S K n n' q x) (S K n n' q y) = dot K x y := by
  rw [dS, dc K (S K n n' q y) n, dc K (S K n n' q y) n', dc K n, dc K n', Sn K n n' q n1 hq, Sn' K n n' q n1' hq, dc K x (S K n n' q y), dS, dc K y x]
  lib_ring

include n1' hq in
theorem per (f : R × R × R) (hf : dot K f n = K.zero) : dot K (S K n n' q f) n' = K.zero := by
  rw [Sn' K n n' q n1' hq, hf]
  lib_ring

/-- **the overlap** -/
theorem ov (f : R × R × R) (hf : dot K f n = K.zero) : dot K f (S K n n' q f) = K.add (dot K f f) (K.neg (K.mul q (K.mul (dot K f n') (dot K f n')))) := by
  rw [dc K f, dS, hf]
  lib_ring

include n1 n1' hq in
/-- **the frame is carried to a frame** -/
theorem full (f1 f2 : R × R × R) (h : ∀ x, K.add (K.add (K.mul (dot K x f1) (dot K x f1)) (K.mul (dot K x f2) (dot K x f2))) (K.mul (dot K x n) (dot K x n)) = dot K x x)
    (x : R × R × R) : K.add (K.add (K.mul (dot K x (S K n n' q f1)) (dot K x (S K n n' q f1))) (K.mul (dot K x (S K n n' q f2)) (dot K x (S K n n' q f2)))) (K.mul (dot K x n') (dot K x n')) = dot K x x := by
  have a := h (S K n n' q x)
  rw [Sn K n n' q n1 hq, pres K n n' q n1 n1' hq] at a
  rw [sym, sym, ← a]
  lib_ring

theorem trace (f1 f2 : R × R × R) (h : ∀ x, K.add (K.add (K.mul (dot K x f1) (dot K x f1)) (K.mul (dot K x f2) (dot K x f2))) (K.mul (dot K x n) (dot K x n)) = dot K x x)
    (x : R × R × R) : K.add (K.mul (dot K x f1) (dot K x f1)) (K.mul (dot K x f2) (dot K x f2)) = K.add (dot K x x) (K.neg (K.mul (dot K x n) (dot K x n))) := by
  rw [← h x]
  lib_ring

/-- **the link of a carried polarisation** -/
theorem lnk (O : ORing K) (f : R × R × R) (hf : dot K f n = K.zero) (f1 : dot K f f = K.one) :
    O.le (K.add K.one (K.neg (K.mul (K.mul (tw K) q) (K.mul (dot K f n') (dot K f n'))))) (K.mul (dot K f (S K n n' q f)) (dot K f (S K n n' q f))) := by
  rw [ov K n n' q f hf, f1]
  refine of_cert K O _ _ _ (TwistGap.sq0 K O (K.mul q (K.mul (dot K f n') (dot K f n')))) ?_
  unfold tw
  lib_ring

end TwFrame
#print axioms TwFrame.dc
#print axioms TwFrame.dot_add
#print axioms TwFrame.dot_rf
#print axioms TwFrame.dS
#print axioms TwFrame.sym
#print axioms TwFrame.Sn
#print axioms TwFrame.Sn'
#print axioms TwFrame.pres
#print axioms TwFrame.per
#print axioms TwFrame.ov
#print axioms TwFrame.full
#print axioms TwFrame.trace
#print axioms TwFrame.lnk

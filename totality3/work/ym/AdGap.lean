/-
  ym/AdGap — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, route e, part 1): two holonomies which do not commute
  leave no flat direction.
    ad_sq    |g a g* − a|² = 4 |v × a|² for a unit quaternion g = (w, v) and a colour vector a
    two      |u × v|² |a|² ≤ 2 (|u|² + |v|²) (|u × a|² + |v × a|²)
    gap      **|u × v|² |a|² ≤ |g a g* − a|² + |h a h* − a|²** for unit quaternions g = (·, u), h = (·, v)
    gap_c    the same with the commutator defect: |g h (h g)* − 1|² |a|² ≤ 4 (|g a g* − a|² + |h a h* − a|²)
    tel      |f(m) − f(0)|² ≤ m Σ |f(i+1) − f(i)|² for colour vectors
    loops    **two closed walks of m steps from one point with the holonomies g and h: |u × v|² |a|² ≤ m (Σ |D|² + Σ |D|²)**, a the value there
  So away from the commuting pairs a covariantly constant field vanishes, with a constant which goes to 0 at the commuting pairs (as it must: there
  the flat direction appears).  In a commutative group the left side is 0.  The gap of the whole form Q0 of ym/BoxAff is not derived here.
  The first part over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.NearComm
import ym.TwPoin

namespace AdGap

open YMChain QBinom UVRec TwistGap SheetSum RectStokes
open SU2Char (cN)

section
variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the rotation of a colour vector -/
def rot (g : H4 R) (a : V3 R) : V3 R := (cj K g ⟨K.zero, a⟩).v
/-- the difference -/
def df3 (a b : V3 R) : V3 R := ad K a (ng K b)
/-- the number 4 -/
def f4 : R := K.add (K.add K.one K.one) (K.add K.one K.one)

theorem ad_gen (g : H4 R) (a : V3 R) : nr K (df3 K (rot K g a) (sc K (qn K g) a)) = K.mul (f4 K) (K.mul (qn K g) (nr K (cr K g.v a))) := by
  cases g with | mk w v =>
  cases v
  cases a
  dsimp only [rot, RectStokes.cj, df3, f4, qm, qc, qn, nr, dot, cr, ad, ng, sc]
  lib_ring

/-- **the change of a colour vector under a rotation** -/
theorem ad_sq (g : H4 R) (a : V3 R) (u : qn K g = K.one) : nr K (df3 K (rot K g a) a) = K.mul (f4 K) (nr K (cr K g.v a)) := by
  have e := ad_gen K g a
  have s : sc K K.one a = a := by
    cases a
    unfold TwistGap.sc
    rw [K.one_mul, K.one_mul, K.one_mul]
  rw [u, s, K.one_mul] at e
  exact e

/-- **two vectors which are not parallel** -/
theorem two (u v a : V3 R) : O.le (K.mul (nr K (cr K u v)) (nr K a))
    (K.mul (K.add K.one K.one) (K.mul (K.add (nr K u) (nr K v)) (K.add (nr K (cr K u a)) (nr K (cr K v a))))) := by
  have p1 := O.mul_nonneg _ _ (nr0 K O u) (nr0 K O (cr K u a))
  have p2 := O.mul_nonneg _ _ (nr0 K O v) (nr0 K O (cr K v a))
  have p3 := nr0 K O (ad K (cr K u (cr K v a)) (cr K v (cr K u a)))
  have p4 := TwistGap.sq0 K O (dot K u (cr K v a))
  have p5 := TwistGap.sq0 K O (dot K v (cr K u a))
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ (nn_add K O _ _ p1 p1) (nn_add K O _ _ p2 p2)) (nn_add K O _ _ p3 (nn_add K O _ _ p4 (nn_add K O _ _ p5 p5)))) ?_
  cases u
  cases v
  cases a
  dsimp only [nr, dot, cr, ad]
  lib_ring

/-- **two holonomies which do not commute** -/
theorem gap (g h : H4 R) (a : V3 R) (ug : qn K g = K.one) (uh : qn K h = K.one) :
    O.le (K.mul (nr K (cr K g.v h.v)) (nr K a)) (K.add (nr K (df3 K (rot K g a) a)) (nr K (df3 K (rot K h a) a))) := by
  rw [ad_sq K g a ug, ad_sq K h a uh]
  have t := two K O g.v h.v a
  have s := nn_add K O _ _ (nr0 K O (cr K g.v a)) (nr0 K O (cr K h.v a))
  have b := O.mul_nonneg _ _ (nn_add K O _ _ (TwistGap.sq0 K O g.w) (TwistGap.sq0 K O h.w)) s
  refine O.le_trans _ _ _ t (of_cert K O _ _ _ (nn_add K O _ _ b b) ?_)
  have e1 : K.mul g.w g.w = K.add K.one (K.neg (nr K g.v)) := by
    rw [← ug]
    unfold TwistGap.qn
    generalize nr K g.v = x
    lib_ring
  have e2 : K.mul h.w h.w = K.add K.one (K.neg (nr K h.v)) := by
    rw [← uh]
    unfold TwistGap.qn
    generalize nr K h.v = x
    lib_ring
  rw [e1, e2]
  unfold f4
  generalize nr K (cr K g.v a) = x
  generalize nr K (cr K h.v a) = y
  generalize nr K g.v = z
  generalize nr K h.v = z'
  lib_ring

/-- **with the commutator defect** -/
theorem gap_c (g h : H4 R) (a : V3 R) (ug : qn K g = K.one) (uh : qn K h = K.one) :
    O.le (K.mul (df K (qm K (qm K g h) (qc K (qm K h g)))) (nr K a)) (K.mul (cN K 4) (K.add (nr K (df3 K (rot K g a) a)) (nr K (df3 K (rot K h a) a)))) := by
  rw [NearComm.com_df K g h ug uh]
  have t := to_sub K O _ _ (gap K O g h a ug uh)
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ t t) (nn_add K O _ _ t t)) ?_
  show K.add (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) _) (K.neg (K.mul (K.mul (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))) _) _)) = _
  generalize nr K (df3 K (rot K g a) a) = x
  generalize nr K (df3 K (rot K h a) a) = y
  generalize nr K (cr K g.v h.v) = z
  generalize nr K a = z'
  lib_ring
end

section
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing
open ExpProdE (sumR)
/-- the square -/
def s2 (x : Q) : Q := ratR.mul x x

theorem tel1 (f : Nat → Q) : ∀ m, sumR ratR (fun i => ratR.add (f (i + 1)) (ratR.neg (f i))) m = ratR.add (f m) (ratR.neg (f 0))
  | 0 => by
    show ratR.zero = ratR.add (f 0) (ratR.neg (f 0))
    generalize f 0 = x
    lib_ring
  | m + 1 => by
    show ratR.add (sumR ratR (fun i => ratR.add (f (i + 1)) (ratR.neg (f i))) m) (ratR.add (f (m + 1)) (ratR.neg (f m))) = _
    rw [tel1 f m]
    generalize f (m + 1) = x
    generalize f m = y
    generalize f 0 = z
    lib_ring

theorem sum3 (f g h : Nat → Q) : ∀ m, sumR ratR (fun i => ratR.add (ratR.add (f i) (g i)) (h i)) m = ratR.add (ratR.add (sumR ratR f m) (sumR ratR g m)) (sumR ratR h m)
  | 0 => by
    show ratR.zero = ratR.add (ratR.add ratR.zero ratR.zero) ratR.zero
    lib_ring
  | m + 1 => by
    show ratR.add (sumR ratR (fun i => ratR.add (ratR.add (f i) (g i)) (h i)) m) (ratR.add (ratR.add (f m) (g m)) (h m)) =
      ratR.add (ratR.add (ratR.add (sumR ratR f m) (f m)) (ratR.add (sumR ratR g m) (g m))) (ratR.add (sumR ratR h m) (h m))
    rw [sum3 f g h m]
    generalize sumR ratR f m = x
    generalize sumR ratR g m = y
    generalize sumR ratR h m = z
    lib_ring

/-- **the difference along a walk** -/
theorem tel (f : Nat → V3 Q) (m : Nat) : ratO.le (nr ratR (df3 ratR (f m) (f 0))) (ratR.mul (cN ratR m) (sumR ratR (fun i => nr ratR (df3 ratR (f (i + 1)) (f i))) m)) := by
  have c : ∀ k : V3 Q → Q, ratO.le (s2 (ratR.add (k (f m)) (ratR.neg (k (f 0))))) (ratR.mul (cN ratR m) (sumR ratR (fun i => s2 (ratR.add (k (f (i + 1))) (ratR.neg (k (f i))))) m)) := fun k => by
    have h := TwPoin.cs (fun i => ratR.add (k (f (i + 1))) (ratR.neg (k (f i)))) m
    rw [tel1 (fun i => k (f i)) m] at h
    exact h
  have e : sumR ratR (fun i => nr ratR (df3 ratR (f (i + 1)) (f i))) m = _ :=
    sum3 (fun i => s2 (ratR.add (f (i + 1)).x (ratR.neg (f i).x))) (fun i => s2 (ratR.add (f (i + 1)).y (ratR.neg (f i).y))) (fun i => s2 (ratR.add (f (i + 1)).z (ratR.neg (f i).z))) m
  rw [e]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (c (fun v => v.x))) (to_sub ratR ratO _ _ (c (fun v => v.y)))) (to_sub ratR ratO _ _ (c (fun v => v.z)))) ?_
  show ratR.add _ (ratR.neg (ratR.add (ratR.add (s2 (ratR.add (f m).x (ratR.neg (f 0).x))) (s2 (ratR.add (f m).y (ratR.neg (f 0).y)))) (s2 (ratR.add (f m).z (ratR.neg (f 0).z))))) = _
  generalize s2 (ratR.add (f m).x (ratR.neg (f 0).x)) = x1
  generalize s2 (ratR.add (f m).y (ratR.neg (f 0).y)) = x2
  generalize s2 (ratR.add (f m).z (ratR.neg (f 0).z)) = x3
  generalize sumR ratR (fun i => s2 (ratR.add (f (i + 1)).x (ratR.neg (f i).x))) m = y1
  generalize sumR ratR (fun i => s2 (ratR.add (f (i + 1)).y (ratR.neg (f i).y))) m = y2
  generalize sumR ratR (fun i => s2 (ratR.add (f (i + 1)).z (ratR.neg (f i).z))) m = y3
  lib_ring

/-- **two closed walks from one point** -/
theorem loops (g h : H4 Q) (ug : qn ratR g = ratR.one) (uh : qn ratR h = ratR.one) (a : V3 Q) (m : Nat) (f f' : Nat → V3 Q) (f0 : f 0 = a) (f0' : f' 0 = a)
    (fm : f m = rot ratR g a) (fm' : f' m = rot ratR h a) : ratO.le (ratR.mul (nr ratR (cr ratR g.v h.v)) (nr ratR a))
      (ratR.mul (cN ratR m) (ratR.add (sumR ratR (fun i => nr ratR (df3 ratR (f (i + 1)) (f i))) m) (sumR ratR (fun i => nr ratR (df3 ratR (f' (i + 1)) (f' i))) m))) := by
  have t := tel f m
  have t' := tel f' m
  rw [f0, fm] at t
  rw [f0', fm'] at t'
  refine ratO.le_trans _ _ _ (gap ratR ratO g h a ug uh) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t) (to_sub ratR ratO _ _ t')) ?_)
  lib_ring
end

end AdGap
#print axioms AdGap.ad_gen
#print axioms AdGap.ad_sq
#print axioms AdGap.two
#print axioms AdGap.gap
#print axioms AdGap.gap_c
#print axioms AdGap.tel1
#print axioms AdGap.sum3
#print axioms AdGap.tel
#print axioms AdGap.loops

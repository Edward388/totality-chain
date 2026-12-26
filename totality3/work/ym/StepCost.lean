/-
  ym/StepCost — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 15): the cost of one step of ym/PathShift for the temporal
  plaquettes of SU(2), exactly.
  S(x,y) = re x y* for unit quaternions; the ends are moved to x g0, y g1 and to x g0*, y g1*, with g0 and g1 commuting.
    two_re    re q g + re q g* = 2 re q re g
    move      **S(x g0, y g1) + S(x g0*, y g1*) = 2 re(y* x) re(g0 g1*)**
    cost      so it is at least 2 S(x,y) − 2 (1 − re g0 g1*): the cost does not depend on x and y
    many      the same summed over a list of links, each with its own displacements
  With the weight exp(β S) this is the step condition with the constant exp(−2β Σ (1 − re g0 g1*)).  When the displacement is taken back in
  T equal steps, 1 − re g0 g1* is of order |h|²/T² for each step (not proved here).  The spatial plaquettes are not in this file.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.BallLoss

namespace StepCost

open YMChain QBinom UVRec TwistGap SheetSum RectStokes GaussSum CellLoss

variable {R : Type} (K : DetChain.CRing R)

theorem two_re (q g : H4 R) : K.add (qm K q g).w (qm K q (qc K g)).w = K.add (K.mul q.w g.w) (K.mul q.w g.w) := by
  cases q with | mk a v =>
  cases v
  cases g with | mk b u =>
  cases u
  dsimp only [qm, qc, dot, ng]
  lib_ring

theorem re_cyc (a b : H4 R) : (qm K a b).w = (qm K b a).w := by
  cases a with | mk a v =>
  cases v
  cases b with | mk b u =>
  cases u
  dsimp only [qm, dot]
  lib_ring

/-- the action of one temporal plaquette -/
def S (x y : H4 R) : R := (qm K x (qc K y)).w

theorem S_q (x y : H4 R) : S K x y = (qm K (qc K y) x).w := re_cyc K _ _

theorem S_mv (x y g h : H4 R) : S K (qm K x g) (qm K y h) = (qm K (qm K (qc K y) x) (qm K g (qc K h))).w := by
  unfold S
  rw [qc_qm, qm_assoc, re_cyc K x]
  have e : qm K (qm K g (qm K (qc K h) (qc K y))) x = qm K (qm K g (qc K h)) (qm K (qc K y) x) := by
    repeat rw [qm_assoc]
  rw [e, re_cyc K]

theorem qcq (q : H4 R) : qc K (qc K q) = q := TorusComb.qcc K q

/-- **both displacements together** -/
theorem move (x y g0 g1 : H4 R) (cm : qm K g0 (qc K g1) = qm K (qc K g1) g0) :
    K.add (S K (qm K x g0) (qm K y g1)) (S K (qm K x (qc K g0)) (qm K y (qc K g1))) =
      K.add (K.mul (S K x y) (qm K g0 (qc K g1)).w) (K.mul (S K x y) (qm K g0 (qc K g1)).w) := by
  have e : qm K (qc K g0) (qc K (qc K g1)) = qc K (qm K g0 (qc K g1)) := by
    rw [cm, qc_qm]
  rw [S_mv, S_mv, e, two_re, S_q]

variable (O : ORing K)

/-- the real part of a unit quaternion is at most 1 -/
theorem re_le (h1 : O.le K.zero K.one) (q : H4 R) (h : qn K q = K.one) : O.le q.w K.one := by
  -- 2 (1 − w) = (1 − w)² + |v|²
  have a := nn_add K O _ _ (sq0 K O (K.add K.one (K.neg q.w))) (nr0 K O q.v)
  have e : K.add (K.mul (K.add K.one (K.neg q.w)) (K.add K.one (K.neg q.w))) (nr K q.v) = K.add (K.add K.one (K.neg q.w)) (K.add K.one (K.neg q.w)) := by
    have i : K.add (K.mul (K.add K.one (K.neg q.w)) (K.add K.one (K.neg q.w))) (nr K q.v) = K.add (K.add K.one (K.neg (K.add q.w q.w))) (qn K q) := by
      unfold qn
      generalize nr K q.v = n
      generalize q.w = w
      lib_ring
    rw [i, h]
    generalize q.w = w
    lib_ring
  rw [e] at a
  cases O.le_total q.w K.one with
  | inl b => exact b
  | inr b =>
    refine of_cert K O _ _ _ (nn_add K O _ _ a (to_sub K O _ _ b)) ?_
    generalize q.w = w
    lib_ring

/-- **the cost of one step** -/
theorem cost (h1 : O.le K.zero K.one) (x y g0 g1 : H4 R) (hx : qn K x = K.one) (hy : qn K y = K.one) (h0 : qn K g0 = K.one) (hg : qn K g1 = K.one)
    (cm : qm K g0 (qc K g1) = qm K (qc K g1) g0) :
    O.le (K.add (K.add (S K x y) (S K x y)) (K.neg (K.add (K.add K.one (K.neg (qm K g0 (qc K g1)).w)) (K.add K.one (K.neg (qm K g0 (qc K g1)).w)))))
      (K.add (S K (qm K x g0) (qm K y g1)) (S K (qm K x (qc K g0)) (qm K y (qc K g1)))) := by
  rw [move K x y g0 g1 cm]
  have a := to_sub K O _ _ (re_le K O h1 (qm K x (qc K y)) (un_mul K _ _ hx (by rw [qn_qc]; exact hy)))
  have b := to_sub K O _ _ (re_le K O h1 (qm K g0 (qc K g1)) (un_mul K _ _ h0 (by rw [qn_qc]; exact hg)))
  have c := O.mul_nonneg _ _ a b
  refine of_cert K O _ _ _ (nn_add K O _ _ c c) ?_
  show _ = K.add (K.mul (K.add K.one (K.neg (S K x y))) _) (K.mul (K.add K.one (K.neg (S K x y))) _)
  generalize S K x y = s
  generalize (qm K g0 (qc K g1)).w = g
  lib_ring

/-- **many links** -/
theorem many (h1 : O.le K.zero K.one) {A : Type} (x y g0 g1 : A → H4 R) (hx : ∀ a, qn K (x a) = K.one) (hy : ∀ a, qn K (y a) = K.one) (h0 : ∀ a, qn K (g0 a) = K.one)
    (hg : ∀ a, qn K (g1 a) = K.one) (cm : ∀ a, qm K (g0 a) (qc K (g1 a)) = qm K (qc K (g1 a)) (g0 a)) (l : List A) :
    O.le (K.add (K.add (sm K (fun a => S K (x a) (y a)) l) (sm K (fun a => S K (x a) (y a)) l))
        (K.neg (sm K (fun a => K.add (K.add K.one (K.neg (qm K (g0 a) (qc K (g1 a))).w)) (K.add K.one (K.neg (qm K (g0 a) (qc K (g1 a))).w))) l)))
      (K.add (sm K (fun a => S K (qm K (x a) (g0 a)) (qm K (y a) (g1 a))) l) (sm K (fun a => S K (qm K (x a) (qc K (g0 a))) (qm K (y a) (qc K (g1 a)))) l)) := by
  have m := sm_mo K O _ _ l (fun a _ => cost K O h1 (x a) (y a) (g0 a) (g1 a) (hx a) (hy a) (h0 a) (hg a) (cm a))
  rw [sm_ad, sm_ad, sm_ad] at m
  have n : ∀ (g : A → R) (l : List A), sm K (fun a => K.neg (g a)) l = K.neg (sm K g l) := fun g l => by
    induction l with
    | nil =>
      show K.zero = K.neg K.zero
      lib_ring
    | cons a l ih =>
      show K.add (K.neg (g a)) (sm K (fun a => K.neg (g a)) l) = K.neg (K.add (g a) (sm K g l))
      rw [ih]
      lib_ring
  rw [n] at m
  exact m

end StepCost

#print axioms StepCost.two_re
#print axioms StepCost.move
#print axioms StepCost.cost
#print axioms StepCost.many

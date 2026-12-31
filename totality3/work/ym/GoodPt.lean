/-
  ym/GoodPt — T45, CL1-b3 (Band0, region of BandP, step 47m-15ad): the point g of ym/OnePt exists.
    chain    y on the unit circle with Re y ≥ 0, every L and ε > 0: there is a rational g on the circle with g^(2^L) near y and Re g^(2^i) > 0 for i < L
             (L square roots, ym/TreeFit.root0)
    good     **for every L and δ > 0 there is g with OnePt.Good L g and g^(2^(L+1)) near − 1 up to δ**
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.OnePt

namespace GoodPt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing RadMom
open UVRec (to_sub of_cert nn_add)
open HalfOb RingForm PowTree

/-- x > 0 if x is near a positive number -/
theorem pos_of (x y e : Q) (h : YMChain.Pos ratR ratO e) (h2 : ratO.le (ratR.add e e) y) (n : ratO.le (ratR.neg e) (ratR.add x (ratR.neg y))) : YMChain.Pos ratR ratO x := by
  have a : ratO.le e x := of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h2) (to_sub ratR ratO _ _ n)) (by lib_ring)
  exact ⟨ratO.le_trans _ _ _ h.1 a, fun z => h.2 (ratO.le_antisymm _ _ (by
    rw [z] at a
    exact a) h.1)⟩

theorem nn2 (x y : Q) (h : ratO.le x y) : ratO.le (ratR.add x x) (ratR.add y y) :=
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (to_sub ratR ratO _ _ h)) (by lib_ring)

/-- the half of a positive number -/
theorem hlf (x : Q) (h : YMChain.Pos ratR ratO x) : ∃ y, YMChain.Pos ratR ratO y ∧ ratR.add y y = x := by
  have e : ratR.add (ratR.mul hf x) (ratR.mul hf x) = x := by
    refine Eq.trans (b := ratR.mul (ratR.add hf hf) x) (by lib_ring) ?_
    rw [hf_e, ratR.one_mul]
  have p2 := ActLog.cN_pos 2 (Nat.succ_pos 1)
  have n : ratO.le ratR.zero (ratR.mul hf x) := by
    refine B3Box.cancelN ratR ratO (SU2Char.cN ratR 2) _ _ p2 (of_cert ratR ratO _ _ _ h.1 ?_)
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) (ratR.mul hf x)) (ratR.neg (ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) ratR.zero)) = x
    refine Eq.trans ?_ e
    generalize ratR.mul hf x = y
    lib_ring
  exact ⟨_, ⟨n, fun z => h.2 (by
    rw [z] at e
    exact e.symm.trans (by lib_ring))⟩, e⟩

/-- squares of near points -/
theorem sq_near (e : Q) (z w : Q × Q) (hz : C1 z) (hw : C1 w) (h : Nr e z.1 z.2 w.1 w.2) :
    Nr (ratR.add (ratR.add e e) (ratR.add e e)) (sq z).1 (sq z).2 (sq w).1 (sq w).2 := by
  obtain ⟨a, b⟩ := ab_nr _ _ _ _ _ h
  have z1 := co1 z.1 z.2 hz
  have z2 := co1 z.2 z.1 (Eq.trans (ratR.add_comm _ _) hz)
  have w1 := co1 w.1 w.2 hw
  have w2 := co1 w.2 w.1 (Eq.trans (ratR.add_comm _ _) hw)
  have m : ∀ x y : Q, ab ratR ratO x ratR.one → ab ratR ratO y e → ab ratR ratO (ratR.mul x y) e := fun x y p q => by
    have t := HomPos.ab_mul2 x y ratR.one e p q
    rw [ratR.one_mul] at t
    exact t
  refine TreeFit.nr_ab _ _ _ _ _ ?_ ?_
  · have t := ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ (m _ _ z1 a) (m _ _ w1 a)) (TreeFit.ng _ _ (ab_add ratR ratO _ _ _ _ (m _ _ z2 b) (m _ _ w2 b)))
    have q : ratR.add (ratR.add (ratR.mul z.1 (ratR.add w.1 (ratR.neg z.1))) (ratR.mul w.1 (ratR.add w.1 (ratR.neg z.1)))) (ratR.neg (ratR.add (ratR.mul z.2 (ratR.add w.2 (ratR.neg z.2))) (ratR.mul w.2 (ratR.add w.2 (ratR.neg z.2))))) = ratR.add (sq w).1 (ratR.neg (sq z).1) := by
      unfold sq
      dsimp only
      lib_ring
    rw [q] at t
    exact t
  · have u := ab_add ratR ratO _ _ _ _ (m _ _ z1 b) (m _ _ w2 a)
    have t := ab_add ratR ratO _ _ _ _ u u
    have q : ratR.add (ratR.add (ratR.mul z.1 (ratR.add w.2 (ratR.neg z.2))) (ratR.mul w.2 (ratR.add w.1 (ratR.neg z.1)))) (ratR.add (ratR.mul z.1 (ratR.add w.2 (ratR.neg z.2))) (ratR.mul w.2 (ratR.add w.1 (ratR.neg z.1)))) = ratR.add (sq w).2 (ratR.neg (sq z).2) := by
      unfold sq
      dsimp only
      lib_ring
    rw [q] at t
    exact t

theorem nr_t (d e f : Q) (x y z : Q × Q) (a : Nr d x.1 x.2 y.1 y.2) (b : Nr e y.1 y.2 z.1 z.2) (h : ratO.le (ratR.add d e) f) : Nr f x.1 x.2 z.1 z.2 := by
  obtain ⟨a1, a2⟩ := ab_nr _ _ _ _ _ a
  obtain ⟨b1, b2⟩ := ab_nr _ _ _ _ _ b
  have k : ∀ p q r : Q, ab ratR ratO (ratR.add q (ratR.neg p)) d → ab ratR ratO (ratR.add r (ratR.neg q)) e → ab ratR ratO (ratR.add r (ratR.neg p)) f := fun p q r s t => by
    have u := ab_le ratR ratO _ _ _ (ab_add ratR ratO _ _ _ _ s t) h
    rw [show ratR.add (ratR.add q (ratR.neg p)) (ratR.add r (ratR.neg q)) = ratR.add r (ratR.neg p) from by lib_ring] at u
    exact u
  exact TreeFit.nr_ab _ _ _ _ _ (k _ _ _ a1 b1) (k _ _ _ a2 b2)

/-- a square root with positive real part -/
theorem root_p (y : Q × Q) (hy : C1 y) (y0 : ratO.le ratR.zero y.1) (δ : Q) (hδ : YMChain.Pos ratR ratO δ) (h1 : ratO.le (ratR.add δ δ) ratR.one) :
    ∃ r : Q × Q, C1 r ∧ YMChain.Pos ratR ratO r.1 ∧ Nr δ y.1 y.2 (sq r).1 (sq r).2 := by
  obtain ⟨a, b, e, p, q⟩ := TreeFit.root0 y.1 y.2 δ hy y0 hδ
  have n0 : a ≠ ratR.zero := fun z => by
    rw [z] at e p
    have e' : ratR.mul b b = ratR.one := Eq.trans (by lib_ring) e
    rw [e'] at p
    -- − 1 − y ≥ − δ
    have o1 := GaussPos.one_nn ratR ratO
    have x := to_sub ratR ratO _ _ p.2
    refine HaarGenS.one_ne (ratO.le_antisymm _ _ ?_ o1)
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ x x) (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h1) (nn_add ratR ratO _ _ y0 y0))) (by lib_ring)
  cases ratO.le_total ratR.zero a with
  | inl s => exact ⟨(a, b), e, ⟨s, n0⟩, TreeFit.nr_ab _ _ _ _ _ p q⟩
  | inr s =>
    have na : ratO.le ratR.zero (ratR.neg a) := of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ s) (by lib_ring)
    refine ⟨(ratR.neg a, ratR.neg b), ?_, ⟨na, fun z => n0 ?_⟩, ?_⟩
    · show ratR.add (ratR.mul (ratR.neg a) (ratR.neg a)) (ratR.mul (ratR.neg b) (ratR.neg b)) = ratR.one
      exact Eq.trans (by lib_ring) e
    · have z' : ratR.neg a = ratR.zero := z
      refine Eq.trans (b := ratR.neg (ratR.neg a)) (by lib_ring) ?_
      rw [z']
      lib_ring
    · have q1 : (sq (ratR.neg a, ratR.neg b)).1 = ratR.add (ratR.mul a a) (ratR.neg (ratR.mul b b)) := by
        unfold sq
        dsimp only
        lib_ring
      have q2 : (sq (ratR.neg a, ratR.neg b)).2 = ratR.mul (ratR.add ratR.one ratR.one) (ratR.mul a b) := by
        unfold sq
        dsimp only
        lib_ring
      rw [q1, q2]
      exact TreeFit.nr_ab _ _ _ _ _ p q

/-- **a chain of square roots** -/
theorem chain : ∀ (L : Nat) (y : Q × Q), C1 y → ratO.le ratR.zero y.1 → ∀ ε, YMChain.Pos ratR ratO ε →
    ∃ g, C1 g ∧ (∀ i, i < L → YMChain.Pos ratR ratO (dq i g).1) ∧ Nr ε y.1 y.2 (dq L g).1 (dq L g).2
  | 0, y, hy, _, ε, he => ⟨y, hy, fun i h => absurd h (Nat.not_lt_zero i), nr_0 _ he.1 _ _⟩
  | L + 1, y, hy, y0, ε, he => by
    obtain ⟨e1, p1, q1⟩ := hlf ε he
    obtain ⟨o, po, qo⟩ := hlf ratR.one (HomPos.pos_ge _ (ratO.le_refl _))
    obtain ⟨δ, pδ, d1, d2⟩ := SphPos.qmin e1 o p1 po
    obtain ⟨r, r1, r2, r3⟩ := root_p y hy y0 δ pδ (by
      rw [← qo]
      exact nn2 _ _ d2)
    obtain ⟨e2, p2, q2⟩ := hlf e1 p1
    obtain ⟨e3, p3, q3⟩ := hlf e2 p2
    obtain ⟨s, ps, qs⟩ := hlf r.1 r2
    obtain ⟨e, pe, h1, h2⟩ := SphPos.qmin e3 s p3 ps
    obtain ⟨g, g1, g2, g3⟩ := chain L r r1 r2.1 e pe
    have cL := c1_d g g1 L
    refine ⟨g, g1, fun i hi => ?_, ?_⟩
    · cases Nat.lt_or_ge i L with
      | inl h => exact g2 i h
      | inr h =>
        have ei : i = L := Nat.le_antisymm (Nat.le_of_lt_succ hi) h
        rw [ei]
        exact pos_of _ r.1 e pe (by
          rw [← qs]
          exact nn2 _ _ h2) g3.1.2
    · refine nr_t _ _ _ y (sq r) (sq (dq L g)) r3 (sq_near e r (dq L g) r1 cL g3) ?_
      have k := nn2 _ _ (nn2 _ _ h1)
      rw [q3, q2] at k
      rw [← q1]
      exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ d1) (to_sub ratR ratO _ _ k)) (by lib_ring)

/-- a point near i with positive real part -/
theorem near_i (t : Q) (ht : YMChain.Pos ratR ratO t) (t1 : ratO.le t ratR.one) : ∃ y : Q × Q, C1 y ∧ YMChain.Pos ratR ratO y.1 ∧ ratO.le y.1 (ratR.add t t) ∧ ratO.le (ratR.add ratR.one (ratR.neg (ratR.add t t))) y.2 := by
  have o1 := GaussPos.one_nn ratR ratO
  have t2 := TwistGap.sq0 ratR ratO t
  have pD : YMChain.Pos ratR ratO (ratR.add ratR.one (ratR.mul t t)) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ t2 (by lib_ring))
  have hD : ratR.mul (ratR.add ratR.one (ratR.mul t t)) (invQ (ratR.add ratR.one (ratR.mul t t))) = ratR.one := mul_invQ _ pD.2
  have pq := SphPos.inv_pos _ pD
  generalize invQ (ratR.add ratR.one (ratR.mul t t)) = q at hD pq
  have q1 : ratO.le q ratR.one := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ t2 pq.1) (by
    rw [← hD]
    lib_ring)
  have c : ratR.add (ratR.mul (ratR.mul (ratR.add t t) q) (ratR.mul (ratR.add t t) q)) (ratR.mul (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) q) (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) q)) = ratR.one := by
    refine Eq.trans (b := ratR.mul (ratR.mul (ratR.add ratR.one (ratR.mul t t)) q) (ratR.mul (ratR.add ratR.one (ratR.mul t t)) q)) (by lib_ring) ?_
    rw [hD, ratR.one_mul]
  have y1 : ratO.le (ratR.mul (ratR.add t t) q) (ratR.add t t) := of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ ht.1 ht.1) (to_sub ratR ratO _ _ q1)) (by lib_ring)
  refine ⟨(ratR.mul (ratR.add t t) q, ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) q), c, HomPos.pos_mul _ _ ⟨nn_add ratR ratO _ _ ht.1 ht.1, fun z => ht.2 ?_⟩ pq, y1, ?_⟩
  · exact ratO.le_antisymm _ _ (of_cert ratR ratO _ _ _ ht.1 (by
      refine Eq.trans (b := ratR.add t (ratR.neg (ratR.add t t))) ?_ (by
        rw [z]
        lib_ring)
      lib_ring)) ht.1
  · -- (1 − t²) q ≥ 1 − 2 t
    have a := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ ht.1 (to_sub ratR ratO _ _ t1)) o1
    have b := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ t2 t2) (to_sub ratR ratO _ _ q1)
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ a a) b) ?_
    show ratR.add (ratR.mul (ratR.add ratR.one (ratR.neg (ratR.mul t t))) q) (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.add t t)))) = _
    refine TwCirc.eq_of_sub _ _ (Eq.trans (b := ratR.add (ratR.mul (ratR.add ratR.one (ratR.mul t t)) q) (ratR.neg ratR.one)) (by lib_ring) ?_)
    rw [hD]
    lib_ring

set_option maxHeartbeats 1000000 in
/-- **the point g** -/
theorem good (L : Nat) (δ : Q) (hδ : YMChain.Pos ratR ratO δ) : ∃ g, OnePt.Good L g ∧ Nr δ (ratR.neg ratR.one) ratR.zero (dq (L + 1) g).1 (dq (L + 1) g).2 := by
  have o1 := GaussPos.one_nn ratR ratO
  have po : YMChain.Pos ratR ratO ratR.one := HomPos.pos_ge _ (ratO.le_refl _)
  obtain ⟨d, pd, d1, d2⟩ := SphPos.qmin δ ratR.one hδ po
  -- 32 t = d
  obtain ⟨t1, p1, q1⟩ := hlf d pd
  obtain ⟨t2, p2, q2⟩ := hlf t1 p1
  obtain ⟨t3, p3, q3⟩ := hlf t2 p2
  obtain ⟨t4, p4, q4⟩ := hlf t3 p3
  obtain ⟨t, pt, q5⟩ := hlf t4 p4
  have hd : d = ratR.mul (SU2Char.cN ratR 32) t := by
    rw [← q1, ← q2, ← q3, ← q4, ← q5]
    show _ = ratR.mul (SU2Char.cN ratR (16 + 16)) t
    rw [SU2Char.cN_add, show SU2Char.cN ratR 16 = SU2Char.cN ratR (8 + 8) from rfl, SU2Char.cN_add, show SU2Char.cN ratR 8 = SU2Char.cN ratR (4 + 4) from rfl, SU2Char.cN_add]
    show _ = ratR.mul (ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))) (ratR.add (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))))) t
    lib_ring
  -- the few multiples of t that are used
  have T : ∀ n, ratO.le ratR.zero (ratR.mul (SU2Char.cN ratR n) t) := fun n => ratO.mul_nonneg _ _ (SU2CharExp.cN_nn ratR ratO o1 n) pt.1
  have t12 : ratO.le (ratR.mul (SU2Char.cN ratR 12) t) d := by
    rw [hd, show SU2Char.cN ratR 32 = SU2Char.cN ratR (12 + 20) from rfl, SU2Char.cN_add]
    exact of_cert ratR ratO _ _ _ (T 20) (by
      generalize SU2Char.cN ratR 12 = a
      generalize SU2Char.cN ratR 20 = b
      lib_ring)
  have t1' : ratO.le t ratR.one := by
    refine ratO.le_trans _ _ _ ?_ d2
    rw [hd, show SU2Char.cN ratR 32 = SU2Char.cN ratR (31 + 1) from rfl, SU2Char.cN_add]
    exact of_cert ratR ratO _ _ _ (T 31) (by
      show ratR.add (ratR.mul (ratR.add (SU2Char.cN ratR 31) (ratR.add ratR.one ratR.zero)) t) (ratR.neg t) = _
      generalize SU2Char.cN ratR 31 = a
      lib_ring)
  obtain ⟨y, y1, y2, y3, y4⟩ := near_i t pt t1'
  obtain ⟨s, ps, qs⟩ := hlf y.1 y2
  obtain ⟨e, pe, h1, h2⟩ := SphPos.qmin t s pt ps
  obtain ⟨g, g1, g2, g3⟩ := chain L y y1 y2.1 e pe
  have cL := c1_d g g1 L
  have c12 : ratO.le (ratR.mul (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)))) t) d := by
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) t12
    show _ = ratR.mul (SU2Char.cN ratR (8 + 4)) t
    rw [SU2Char.cN_add, show SU2Char.cN ratR 8 = SU2Char.cN ratR (4 + 4) from rfl, SU2Char.cN_add]
    show _ = ratR.mul (ratR.add (ratR.add (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))))) t
    lib_ring
  -- Im g^(2^L) ≥ 1 − 3 t
  have im : ratO.le (ratR.add ratR.one (ratR.neg (ratR.add t (ratR.add t t)))) (dq L g).2 := by
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ y4) (to_sub ratR ratO _ _ g3.2.2)) (to_sub ratR ratO _ _ h1)) (by lib_ring)
  have s12 := to_sub ratR ratO _ _ (ratO.le_trans _ _ _ c12 d2)
  refine ⟨g, ⟨g1, fun i hi => ?_, ?_, ?_⟩, ?_⟩
  · cases Nat.lt_or_ge i L with
    | inl h => exact g2 i h
    | inr h =>
      have ei : i = L := Nat.le_antisymm (Nat.le_of_lt_succ hi) h
      rw [ei]
      exact pos_of _ y.1 e pe (by
        rw [← qs]
        exact nn2 _ _ h2) g3.1.2
  · refine ratO.le_trans _ _ _ ?_ im
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ s12 (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ pt.1 (nn_add ratR ratO _ _ pt.1 pt.1)) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ pt.1 (nn_add ratR ratO _ _ pt.1 pt.1)) (nn_add ratR ratO _ _ pt.1 (nn_add ratR ratO _ _ pt.1 pt.1))))) (by lib_ring)
  · have i4 := nn2 _ _ (nn2 _ _ im)
    show ratO.le (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (dq L g).2)
    generalize (dq L g).2 = z at i4 ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ i4) s12) (by lib_ring)
  · -- the square
    show Nr δ (ratR.neg ratR.one) ratR.zero (sq (dq L g)).1 (sq (dq L g)).2
    have x := sq_near e y (dq L g) y1 cL g3
    have k := nn2 _ _ (nn2 _ _ h1)
    have b2 := co1 y.2 y.1 (Eq.trans (ratR.add_comm _ _) y1)
    have b1 := co1 y.1 y.2 y1
    have n1 : ab ratR ratO y.1 (ratR.add t t) := ⟨y3, of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ y2.1 (nn_add ratR ratO _ _ pt.1 pt.1)) (by lib_ring)⟩
    have m1 := HomPos.ab_mul2 y.1 y.1 ratR.one (ratR.add t t) b1 n1
    have m2 := HomPos.ab_mul2 y.2 y.1 ratR.one (ratR.add t t) b2 n1
    have m1' := ab_add ratR ratO _ _ _ _ m1 m1
    have m2' := ab_add ratR ratO _ _ _ _ m2 m2
    have c1y : ratR.add (ratR.mul y.1 y.1) (ratR.mul y.2 y.2) = ratR.one := y1
    have w : Nr (ratR.add (ratR.mul ratR.one (ratR.add t t)) (ratR.mul ratR.one (ratR.add t t))) (ratR.neg ratR.one) ratR.zero (sq y).1 (sq y).2 := by
      refine TreeFit.nr_ab _ _ _ _ _ ?_ ?_
      · have u : ratR.add (ratR.mul y.1 y.1) (ratR.mul y.1 y.1) = ratR.add (sq y).1 (ratR.neg (ratR.neg ratR.one)) := by
          have v : ratR.add (sq y).1 (ratR.neg (ratR.neg (ratR.add (ratR.mul y.1 y.1) (ratR.mul y.2 y.2)))) = ratR.add (ratR.mul y.1 y.1) (ratR.mul y.1 y.1) := by
            unfold sq
            dsimp only
            lib_ring
          rw [c1y] at v
          exact v.symm
        rw [u] at m1'
        exact m1'
      · have u : ratR.add (ratR.mul y.2 y.1) (ratR.mul y.2 y.1) = ratR.add (sq y).2 (ratR.neg ratR.zero) := by
          unfold sq
          dsimp only
          lib_ring
        rw [u] at m2'
        exact m2'
    refine nr_t _ _ _ (ratR.neg ratR.one, ratR.zero) (sq y) (sq (dq L g)) w x (ratO.le_trans _ _ _ ?_ (ratO.le_trans _ _ _ c12 d1))
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k) (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ pt.1 pt.1) (nn_add ratR ratO _ _ pt.1 pt.1))) (by lib_ring)

end GoodPt
#print axioms GoodPt.pos_of
#print axioms GoodPt.nn2
#print axioms GoodPt.hlf
#print axioms GoodPt.sq_near
#print axioms GoodPt.nr_t
#print axioms GoodPt.root_p
#print axioms GoodPt.chain
#print axioms GoodPt.near_i
#print axioms GoodPt.good

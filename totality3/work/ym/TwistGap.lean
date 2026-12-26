/-
  ym/TwistGap — T45, CL1-b: the algebra behind the minimal action of the doubly twisted box.
  In a box twisted in the planes (1,2) and (0,3) a configuration of zero action would give four unit quaternions a, b, c, d with
  a b = − b a, c d = − d c and all other pairs commuting.  That is impossible: what commutes with two anticommuting unit quaternions
  is ± 1.  Here is the quantitative form, over every ordered commutative ring.
    lagr, trip, jac   |u|²|v|² = (u·v)² + |u×v|²,  (u×v)·w = u·(v×w),  (u×v)×w = u×(v×w) − v×(u×w)
    com_re            re(a b (b a)*) = |a|²|b|² − 2 |a×b|²   (vector parts)
    comm_cen          **|a×b|² |c|² ≤ 3 (|a×c|² + |b×c|²)** for |a|, |b| ≤ 1: nearly commuting with a and b, c is nearly central
    gap               **2(1 + τ(a,b)) + 2(1 + τ(c,d)) + 3 Σ (1 − τ) ≥ 4** for unit quaternions, τ = re of the commutator, the sum over
                      the four pairs (a,c), (a,d), (b,c), (b,d)
  Status: algebra of four quaternions only; the passage to the action of the box is not in this file.
  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.QuatUnit

namespace TwistGap

open YMChain QBinom UVRec

/-- vectors with three entries -/
structure V3 (R : Type) where
  x : R
  y : R
  z : R

/-- quaternions: real part and vector part -/
structure H4 (R : Type) where
  w : R
  v : V3 R

variable {R : Type} (K : DetChain.CRing R)

def dot (u v : V3 R) : R := K.add (K.add (K.mul u.x v.x) (K.mul u.y v.y)) (K.mul u.z v.z)
def nr (u : V3 R) : R := dot K u u
def cr (u v : V3 R) : V3 R :=
  ⟨K.add (K.mul u.y v.z) (K.neg (K.mul u.z v.y)), K.add (K.mul u.z v.x) (K.neg (K.mul u.x v.z)), K.add (K.mul u.x v.y) (K.neg (K.mul u.y v.x))⟩
def ad (u v : V3 R) : V3 R := ⟨K.add u.x v.x, K.add u.y v.y, K.add u.z v.z⟩
def ng (u : V3 R) : V3 R := ⟨K.neg u.x, K.neg u.y, K.neg u.z⟩
def sc (s : R) (u : V3 R) : V3 R := ⟨K.mul s u.x, K.mul s u.y, K.mul s u.z⟩

/-- the product of quaternions -/
def qm (a b : H4 R) : H4 R := ⟨K.add (K.mul a.w b.w) (K.neg (dot K a.v b.v)), ad K (ad K (sc K a.w b.v) (sc K b.w a.v)) (cr K a.v b.v)⟩
/-- the conjugate -/
def qc (a : H4 R) : H4 R := ⟨a.w, ng K a.v⟩
/-- the square norm -/
def qn (a : H4 R) : R := K.add (K.mul a.w a.w) (nr K a.v)
/-- the real part of the commutator a b a* b* -/
def tau (a b : H4 R) : R := (qm K (qm K a b) (qm K (qc K a) (qc K b))).w

theorem lagr (u v : V3 R) : K.mul (nr K u) (nr K v) = K.add (K.mul (dot K u v) (dot K u v)) (nr K (cr K u v)) := by
  cases u; cases v
  dsimp only [nr, dot, cr]
  lib_ring

theorem trip (u v w : V3 R) : dot K (cr K u v) w = dot K u (cr K v w) := by
  cases u; cases v; cases w
  dsimp only [dot, cr]
  lib_ring

theorem jac (u v w : V3 R) : cr K (cr K u v) w = ad K (cr K u (cr K v w)) (ng K (cr K v (cr K u w))) := by
  cases u with | mk a b c =>
  cases v with | mk d e f =>
  cases w with | mk g h i =>
  have e1 : ∀ x x' y y' z z' : R, x = x' → y = y' → z = z' → (⟨x, y, z⟩ : V3 R) = ⟨x', y', z'⟩ := fun _ _ _ _ _ _ p q r => by rw [p, q, r]
  dsimp only [cr, ad, ng]
  exact e1 _ _ _ _ _ _ (by lib_ring) (by lib_ring) (by lib_ring)

/-- the parallelogram identity -/
theorem para (u v : V3 R) : K.add (nr K (ad K u (ng K v))) (nr K (ad K u v)) = K.add (K.add (nr K u) (nr K u)) (K.add (nr K v) (nr K v)) := by
  cases u; cases v
  dsimp only [nr, dot, ad, ng]
  lib_ring

theorem com_re (a b : H4 R) : tau K a b = K.add (K.mul (qn K a) (qn K b)) (K.neg (K.add (nr K (cr K a.v b.v)) (nr K (cr K a.v b.v)))) := by
  cases a with | mk a0 av =>
  cases av
  cases b with | mk b0 bv =>
  cases bv
  dsimp only [tau, qm, qc, qn, nr, dot, cr, ad, ng, sc]
  lib_ring

variable (O : ORing K)

theorem sq0 (a : R) : O.le K.zero (K.mul a a) := QuatUnit.sq_nn K O a

theorem nr0 (u : V3 R) : O.le K.zero (nr K u) := nn_add K O _ _ (nn_add K O _ _ (sq0 K O _) (sq0 K O _)) (sq0 K O _)

theorem cs (u v : V3 R) : O.le (K.mul (dot K u v) (dot K u v)) (K.mul (nr K u) (nr K v)) :=
  of_cert K O _ _ _ (nr0 K O (cr K u v)) (by
    rw [lagr]
    lib_ring)

theorem cr_le (u v : V3 R) : O.le (nr K (cr K u v)) (K.mul (nr K u) (nr K v)) :=
  of_cert K O _ _ _ (sq0 K O (dot K u v)) (by
    rw [lagr]
    lib_ring)

/-- a factor in [0, 1] may be dropped -/
theorem drop (x y : R) (hx : O.le x K.one) (hy : O.le K.zero y) : O.le (K.mul x y) y :=
  of_cert K O _ _ _ (O.mul_nonneg _ _ (to_sub K O _ _ hx) hy) (by lib_ring)

def thr (x : R) : R := K.add (K.add x x) x

/-- **nearly commuting with a and b, c is nearly central** -/
theorem comm_cen (a b c : V3 R) (ha : O.le (nr K a) K.one) (hb : O.le (nr K b) K.one) :
    O.le (K.mul (nr K (cr K a b)) (nr K c)) (thr K (K.add (nr K (cr K a c)) (nr K (cr K b c)))) := by
  have h1 : O.le (K.mul (dot K (cr K a b) c) (dot K (cr K a b) c)) (nr K (cr K b c)) := by
    rw [trip]
    exact O.le_trans _ _ _ (cs K O a (cr K b c)) (drop K O _ _ ha (nr0 K O _))
  have h2 := O.le_trans _ _ _ (cr_le K O a (cr K b c)) (drop K O _ _ ha (nr0 K O _))
  have h3 := O.le_trans _ _ _ (cr_le K O b (cr K a c)) (drop K O _ _ hb (nr0 K O _))
  have p := para K (cr K a (cr K b c)) (cr K b (cr K a c))
  rw [← jac] at p
  have h4 := nr0 K O (ad K (cr K a (cr K b c)) (cr K b (cr K a c)))
  have h5 := nr0 K O (cr K a c)
  rw [lagr K (cr K a b) c]
  generalize nr K (cr K (cr K a b) c) = n at p ⊢
  generalize nr K (ad K (cr K a (cr K b c)) (cr K b (cr K a c))) = m at p h4
  generalize nr K (cr K a (cr K b c)) = s at p h2
  generalize nr K (cr K b (cr K a c)) = t at p h3
  generalize nr K (cr K a c) = x at h3 h5 ⊢
  generalize nr K (cr K b c) = y at h1 h2 ⊢
  generalize K.mul (dot K (cr K a b) c) (dot K (cr K a b) c) = q at h1 ⊢
  have e : n = K.add (K.add (K.add s s) (K.add t t)) (K.neg m) := by
    rw [← p]
    lib_ring
  rw [e]
  refine of_cert K O _ _ (K.add (K.add (K.add y (K.neg q)) (K.add (K.add y (K.neg s)) (K.add y (K.neg s)))) (K.add (K.add (K.add x (K.neg t)) (K.add x (K.neg t))) (K.add m x))) ?_ ?_
  · exact nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ h1) (nn_add K O _ _ (to_sub K O _ _ h2) (to_sub K O _ _ h2)))
      (nn_add K O _ _ (nn_add K O _ _ (to_sub K O _ _ h3) (to_sub K O _ _ h3)) (nn_add K O _ _ h4 h5))
  · unfold thr
    lib_ring

theorem vec_le (a : H4 R) (ha : qn K a = K.one) : O.le (nr K a.v) K.one :=
  of_cert K O _ _ _ (sq0 K O a.w) (by
    rw [← ha]
    unfold qn
    lib_ring)

theorem cr_swap (u v : V3 R) : nr K (cr K u v) = nr K (cr K v u) := by
  cases u; cases v
  dsimp only [nr, dot, cr]
  lib_ring

def dbl (x : R) : R := K.add x x

/-- **the gap**: the six commutator defects of four unit quaternions, two pairs twisted, cannot all be small -/
theorem gap (a b c d : H4 R) (ha : qn K a = K.one) (hb : qn K b = K.one) (hc : qn K c = K.one) (hd : qn K d = K.one) :
    O.le (dbl K (dbl K K.one))
      (K.add (K.add (dbl K (K.add K.one (tau K a b))) (dbl K (K.add K.one (tau K c d))))
        (thr K (K.add (K.add (K.add K.one (K.neg (tau K a c))) (K.add K.one (K.neg (tau K b c)))) (K.add (K.add K.one (K.neg (tau K a d))) (K.add K.one (K.neg (tau K b d))))))) := by
  have va := vec_le K O a ha
  have vb := vec_le K O b hb
  have vc := vec_le K O c hc
  have vd := vec_le K O d hd
  have qa : O.le (nr K (cr K c.v d.v)) (nr K c.v) := O.le_trans _ _ _ (cr_le K O _ _) (by
    rw [K.mul_comm]
    exact drop K O _ _ vd (nr0 K O _))
  have qb : O.le (nr K (cr K c.v d.v)) (nr K d.v) := O.le_trans _ _ _ (cr_le K O _ _) (drop K O _ _ vc (nr0 K O _))
  have pl : O.le (nr K (cr K a.v b.v)) K.one := O.le_trans _ _ _ (cr_le K O _ _) (O.le_trans _ _ _ (drop K O _ _ va (nr0 K O _)) vb)
  have ql : O.le (nr K (cr K c.v d.v)) K.one := O.le_trans _ _ _ qa vc
  have m1 := comm_cen K O a.v b.v c.v va vb
  have m2 := comm_cen K O a.v b.v d.v va vb
  have p0 := nr0 K O (cr K a.v b.v)
  have n1 := O.mul_nonneg _ _ p0 (to_sub K O _ _ qa)
  have n2 := O.mul_nonneg _ _ p0 (to_sub K O _ _ qb)
  have n3 := O.mul_nonneg _ _ (to_sub K O _ _ pl) (to_sub K O _ _ ql)
  rw [com_re, com_re, com_re, com_re, com_re, com_re, ha, hb, hc, hd]
  generalize nr K (cr K a.v b.v) = P at *
  generalize nr K (cr K c.v d.v) = Q at *
  generalize nr K (cr K a.v c.v) = x1 at *
  generalize nr K (cr K b.v c.v) = x2 at *
  generalize nr K (cr K a.v d.v) = x3 at *
  generalize nr K (cr K b.v d.v) = x4 at *
  generalize nr K c.v = C at *
  generalize nr K d.v = D at *
  have t1 := to_sub K O _ _ m1
  have t2 := to_sub K O _ _ m2
  have s1 := nn_add K O _ _ t1 n1
  have s2 := nn_add K O _ _ t2 n2
  have s := nn_add K O _ _ s1 s2
  have w2 := nn_add K O _ _ n3 n3
  have w4 := nn_add K O _ _ w2 w2
  refine of_cert K O _ _ _ (nn_add K O _ _ (nn_add K O _ _ s s) w4) ?_
  unfold thr dbl
  lib_ring

end TwistGap

#print axioms TwistGap.com_re
#print axioms TwistGap.comm_cen
#print axioms TwistGap.gap

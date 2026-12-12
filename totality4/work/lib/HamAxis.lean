/-
  lib/HamAxis.lean — T46 shared library: the vector form of quaternion rotations (any commutative ring;
  dot, cross, app and R(u) = rot3 u as in lib/HamRotKer and lib/HamRot3; q = Im u = (b, c, d)):
    pure_mul       (0, v)(0, w) = (−v·w, v × w)
    comm_formula   u v − v u = (0, 2 (Im u × Im v))
    rod_vec        R(u) w = (a² − q·q) w + 2 (q·w) q + 2a (q × w)
    axis_fixed     R(u) q = N(u) q
    lagrange_id    (v × w)·(v × w) = (v·v)(w·w) − (v·w)²   (cross-product form of lib/LagrangeId for n = 3)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamRotKer

namespace LibHamAxis
open DetChain LibRing LibHamSplit LibHamSL2 LibHamRot3 LibHamRotKer

variable {R : Type} (K : CRing R)

def im (u : Q4 R) : R × R × R := (u.b, u.c, u.d)

def pure (v : R × R × R) : Q4 R := ⟨K.zero, v.1, v.2.1, v.2.2⟩

def smul3 (s : R) (v : R × R × R) : R × R × R := (K.mul s v.1, K.mul s v.2.1, K.mul s v.2.2)

def add3 (v w : R × R × R) : R × R × R := (K.add v.1 w.1, K.add v.2.1 w.2.1, K.add v.2.2 w.2.2)

theorem pure_mul : ∀ v w : R × R × R,
    hmul K (pure K v) (pure K w) = ⟨K.neg (dot K v w), (cross K v w).1, (cross K v w).2.1, (cross K v w).2.2⟩
  | (x1, x2, x3), (y1, y2, y3) => by
    apply q4_ext <;> (simp only [pure, hmul, hmulG, dot, cross]; lib_ring)

theorem comm_formula : ∀ u v : Q4 R,
    (⟨K.add (hmul K u v).a (K.neg (hmul K v u).a), K.add (hmul K u v).b (K.neg (hmul K v u).b),
      K.add (hmul K u v).c (K.neg (hmul K v u).c), K.add (hmul K u v).d (K.neg (hmul K v u).d)⟩ : Q4 R) =
    ⟨K.zero, K.mul (two K) (cross K (im u) (im v)).1, K.mul (two K) (cross K (im u) (im v)).2.1,
      K.mul (two K) (cross K (im u) (im v)).2.2⟩
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply q4_ext <;> (simp only [hmul, hmulG, cross, im, two]; lib_ring)

theorem rod_vec : ∀ (u : Q4 R) (w : R × R × R),
    app K (rot3 K u) w = add3 K (add3 K (smul3 K (K.add (K.mul u.a u.a) (K.neg (dot K (im u) (im u)))) w)
      (smul3 K (K.mul (two K) (dot K (im u) w)) (im u))) (smul3 K (K.mul (two K) u.a) (cross K (im u) w))
  | ⟨a, b, c, d⟩, (y1, y2, y3) => by
    apply Prod.ext
    · simp only [app, rot3, add3, smul3, dot, cross, im, two]; lib_ring
    apply Prod.ext
    · simp only [app, rot3, add3, smul3, dot, cross, im, two]; lib_ring
    · simp only [app, rot3, add3, smul3, dot, cross, im, two]; lib_ring

theorem axis_fixed : ∀ u : Q4 R, app K (rot3 K u) (im u) = smul3 K (hnorm K u) (im u)
  | ⟨a, b, c, d⟩ => by
    apply Prod.ext
    · simp only [app, rot3, smul3, hnorm, im, two]; lib_ring
    apply Prod.ext
    · simp only [app, rot3, smul3, hnorm, im, two]; lib_ring
    · simp only [app, rot3, smul3, hnorm, im, two]; lib_ring

theorem lagrange_id : ∀ v w : R × R × R,
    dot K (cross K v w) (cross K v w) = K.add (K.mul (dot K v v) (dot K w w)) (K.neg (K.mul (dot K v w) (dot K v w)))
  | (x1, x2, x3), (y1, y2, y3) => by
    simp only [dot, cross]; lib_ring

end LibHamAxis

#print axioms LibHamAxis.pure_mul
#print axioms LibHamAxis.comm_formula
#print axioms LibHamAxis.rod_vec
#print axioms LibHamAxis.axis_fixed
#print axioms LibHamAxis.lagrange_id

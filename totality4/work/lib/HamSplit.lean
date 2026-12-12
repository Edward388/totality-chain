/-
  lib/HamSplit.lean — T46 shared library: the quaternion algebra (−1, s) over a commutative ring and its map to
  2×2 matrices; for s = −1 (Hamilton quaternions) and x² + y² = −1 (lib/SumTwoSqFp) this splits H(F_p) ≅ M_2(F_p).
    Q4, M2            a + b i + c j + d k, and [[m00, m01], [m10, m11]]
    hmulG s           product with i² = −1, j² = s, k = i j = −j i      (hmul = hmulG (−1): Hamilton)
    mmul, det2        matrix product, determinant
    phi x y u         a I + b [[0,1],[−1,0]] + c [[x,y],[y,−x]] + d [[y,−x],[−x,−y]]
    phi_mulG          φ(u v) = φ(u) φ(v) for hmulG (x² + y²)          (an identity)
    phi_mul           x² + y² = −1 ⇒ φ(u v) = φ(u) φ(v) for the Hamilton product
    det_phiG, det_phi det φ(u) = a² + b² − s (c² + d²); for x² + y² = −1 it is a² + b² + c² + d²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SumTwoSqFp

namespace LibHamSplit
open DetChain LibRing

structure Q4 (R : Type) where
  a : R
  b : R
  c : R
  d : R

structure M2 (R : Type) where
  m00 : R
  m01 : R
  m10 : R
  m11 : R

variable {R : Type} (K : CRing R)

theorem q4_ext : ∀ {u v : Q4 R}, u.a = v.a → u.b = v.b → u.c = v.c → u.d = v.d → u = v
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

theorem m2_ext : ∀ {u v : M2 R}, u.m00 = v.m00 → u.m01 = v.m01 → u.m10 = v.m10 → u.m11 = v.m11 → u = v
  | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl

/-- Product in the quaternion algebra with i² = −1, j² = s, k = i j. -/
def hmulG (s : R) (u v : Q4 R) : Q4 R :=
  ⟨K.add (K.add (K.mul u.a v.a) (K.neg (K.mul u.b v.b))) (K.add (K.mul s (K.mul u.c v.c)) (K.mul s (K.mul u.d v.d))),
   K.add (K.add (K.mul u.a v.b) (K.mul u.b v.a)) (K.add (K.neg (K.mul s (K.mul u.c v.d))) (K.mul s (K.mul u.d v.c))),
   K.add (K.add (K.mul u.a v.c) (K.mul u.c v.a)) (K.add (K.neg (K.mul u.b v.d)) (K.mul u.d v.b)),
   K.add (K.add (K.mul u.a v.d) (K.mul u.d v.a)) (K.add (K.mul u.b v.c) (K.neg (K.mul u.c v.b)))⟩

/-- The Hamilton product. -/
def hmul (u v : Q4 R) : Q4 R := hmulG K (K.neg K.one) u v

def mmul (P Q : M2 R) : M2 R :=
  ⟨K.add (K.mul P.m00 Q.m00) (K.mul P.m01 Q.m10), K.add (K.mul P.m00 Q.m01) (K.mul P.m01 Q.m11),
   K.add (K.mul P.m10 Q.m00) (K.mul P.m11 Q.m10), K.add (K.mul P.m10 Q.m01) (K.mul P.m11 Q.m11)⟩

def det2 (P : M2 R) : R := K.add (K.mul P.m00 P.m11) (K.neg (K.mul P.m01 P.m10))

def phi (x y : R) (u : Q4 R) : M2 R :=
  ⟨K.add u.a (K.add (K.mul u.c x) (K.mul u.d y)), K.add u.b (K.add (K.mul u.c y) (K.neg (K.mul u.d x))),
   K.add (K.neg u.b) (K.add (K.mul u.c y) (K.neg (K.mul u.d x))), K.add u.a (K.neg (K.add (K.mul u.c x) (K.mul u.d y)))⟩

theorem phi_mulG (x y : R) : ∀ u v : Q4 R,
    phi K x y (hmulG K (K.add (K.mul x x) (K.mul y y)) u v) = mmul K (phi K x y u) (phi K x y v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply m2_ext
    · show K.add (K.add (K.add (K.mul a1 a2) (K.neg (K.mul b1 b2))) (K.add (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul c1 c2)) (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul d1 d2)))) (K.add (K.mul (K.add (K.add (K.mul a1 c2) (K.mul c1 a2)) (K.add (K.neg (K.mul b1 d2)) (K.mul d1 b2))) x) (K.mul (K.add (K.add (K.mul a1 d2) (K.mul d1 a2)) (K.add (K.mul b1 c2) (K.neg (K.mul c1 b2)))) y))
        = K.add (K.mul (K.add a1 (K.add (K.mul c1 x) (K.mul d1 y))) (K.add a2 (K.add (K.mul c2 x) (K.mul d2 y)))) (K.mul (K.add b1 (K.add (K.mul c1 y) (K.neg (K.mul d1 x)))) (K.add (K.neg b2) (K.add (K.mul c2 y) (K.neg (K.mul d2 x)))))
      lib_ring
    · show K.add (K.add (K.add (K.mul a1 b2) (K.mul b1 a2)) (K.add (K.neg (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul c1 d2))) (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul d1 c2)))) (K.add (K.mul (K.add (K.add (K.mul a1 c2) (K.mul c1 a2)) (K.add (K.neg (K.mul b1 d2)) (K.mul d1 b2))) y) (K.neg (K.mul (K.add (K.add (K.mul a1 d2) (K.mul d1 a2)) (K.add (K.mul b1 c2) (K.neg (K.mul c1 b2)))) x)))
        = K.add (K.mul (K.add a1 (K.add (K.mul c1 x) (K.mul d1 y))) (K.add b2 (K.add (K.mul c2 y) (K.neg (K.mul d2 x))))) (K.mul (K.add b1 (K.add (K.mul c1 y) (K.neg (K.mul d1 x)))) (K.add a2 (K.neg (K.add (K.mul c2 x) (K.mul d2 y)))))
      lib_ring
    · show K.add (K.neg (K.add (K.add (K.mul a1 b2) (K.mul b1 a2)) (K.add (K.neg (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul c1 d2))) (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul d1 c2))))) (K.add (K.mul (K.add (K.add (K.mul a1 c2) (K.mul c1 a2)) (K.add (K.neg (K.mul b1 d2)) (K.mul d1 b2))) y) (K.neg (K.mul (K.add (K.add (K.mul a1 d2) (K.mul d1 a2)) (K.add (K.mul b1 c2) (K.neg (K.mul c1 b2)))) x)))
        = K.add (K.mul (K.add (K.neg b1) (K.add (K.mul c1 y) (K.neg (K.mul d1 x)))) (K.add a2 (K.add (K.mul c2 x) (K.mul d2 y)))) (K.mul (K.add a1 (K.neg (K.add (K.mul c1 x) (K.mul d1 y)))) (K.add (K.neg b2) (K.add (K.mul c2 y) (K.neg (K.mul d2 x)))))
      lib_ring
    · show K.add (K.add (K.add (K.mul a1 a2) (K.neg (K.mul b1 b2))) (K.add (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul c1 c2)) (K.mul (K.add (K.mul x x) (K.mul y y)) (K.mul d1 d2)))) (K.neg (K.add (K.mul (K.add (K.add (K.mul a1 c2) (K.mul c1 a2)) (K.add (K.neg (K.mul b1 d2)) (K.mul d1 b2))) x) (K.mul (K.add (K.add (K.mul a1 d2) (K.mul d1 a2)) (K.add (K.mul b1 c2) (K.neg (K.mul c1 b2)))) y)))
        = K.add (K.mul (K.add (K.neg b1) (K.add (K.mul c1 y) (K.neg (K.mul d1 x)))) (K.add b2 (K.add (K.mul c2 y) (K.neg (K.mul d2 x))))) (K.mul (K.add a1 (K.neg (K.add (K.mul c1 x) (K.mul d1 y)))) (K.add a2 (K.neg (K.add (K.mul c2 x) (K.mul d2 y)))))
      lib_ring

/-- **H(F_p) → M_2(F_p) is multiplicative** when x² + y² = −1. -/
theorem phi_mul (x y : R) (h : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (u v : Q4 R) :
    phi K x y (hmul K u v) = mmul K (phi K x y u) (phi K x y v) := by
  rw [← phi_mulG K x y u v, h]; rfl

theorem det_phiG (x y : R) : ∀ u : Q4 R,
    det2 K (phi K x y u) = K.add (K.add (K.mul u.a u.a) (K.mul u.b u.b))
      (K.neg (K.mul (K.add (K.mul x x) (K.mul y y)) (K.add (K.mul u.c u.c) (K.mul u.d u.d))))
  | ⟨a, b, c, d⟩ => by
    show K.add (K.mul (K.add a (K.add (K.mul c x) (K.mul d y))) (K.add a (K.neg (K.add (K.mul c x) (K.mul d y)))))
        (K.neg (K.mul (K.add b (K.add (K.mul c y) (K.neg (K.mul d x)))) (K.add (K.neg b) (K.add (K.mul c y) (K.neg (K.mul d x))))))
      = K.add (K.add (K.mul a a) (K.mul b b)) (K.neg (K.mul (K.add (K.mul x x) (K.mul y y)) (K.add (K.mul c c) (K.mul d d))))
    lib_ring

theorem det_phi (x y : R) (h : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (u : Q4 R) :
    det2 K (phi K x y u) = K.add (K.add (K.mul u.a u.a) (K.mul u.b u.b)) (K.add (K.mul u.c u.c) (K.mul u.d u.d)) := by
  rw [det_phiG, h]; generalize K.add (K.mul u.a u.a) (K.mul u.b u.b) = p; generalize K.add (K.mul u.c u.c) (K.mul u.d u.d) = q
  lib_ring

end LibHamSplit

#print axioms LibHamSplit.q4_ext
#print axioms LibHamSplit.m2_ext
#print axioms LibHamSplit.phi_mulG
#print axioms LibHamSplit.phi_mul
#print axioms LibHamSplit.det_phiG
#print axioms LibHamSplit.det_phi

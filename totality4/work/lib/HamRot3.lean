/-
  lib/HamRot3.lean — T46 shared library: the Euler–Rodrigues matrix of the conjugation action of lib/HamAdj
  (any commutative ring; u = a + b i + c j + d k, N = a² + b² + c² + d²):
    M3, rot3 u     R = [[a²+b²−c²−d², 2(bc−ad), 2(bd+ac)], [2(bc+ad), a²−b²+c²−d², 2(cd−ab)], [2(bd−ac), 2(cd+ab), a²−b²−c²+d²]]
    act_pure       u (0, v) ū = (0, R v)
    rot3_orth      Rᵀ R = N² I
    det_rot3       det R = N³
    rot3_one, rot3_neg     R(1) = I, R(−u) = R(u)
    rot3_mul       R(u1 u2) = R(u1) R(u2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamAdj

namespace LibHamRot3
open DetChain LibRing LibHamSplit LibHamSplitInj LibHamSL2 LibHamAdj

structure M3 (R : Type) where
  r11 : R
  r12 : R
  r13 : R
  r21 : R
  r22 : R
  r23 : R
  r31 : R
  r32 : R
  r33 : R

variable {R : Type} (K : CRing R)

theorem m3_ext : ∀ {P Q : M3 R}, P.r11 = Q.r11 → P.r12 = Q.r12 → P.r13 = Q.r13 → P.r21 = Q.r21 → P.r22 = Q.r22 →
    P.r23 = Q.r23 → P.r31 = Q.r31 → P.r32 = Q.r32 → P.r33 = Q.r33 → P = Q
  | ⟨_, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl => rfl

def two : R := K.add K.one K.one

def rot3 (u : Q4 R) : M3 R :=
  ⟨K.add (K.add (K.mul u.a u.a) (K.mul u.b u.b)) (K.neg (K.add (K.mul u.c u.c) (K.mul u.d u.d))),
   K.mul (two K) (K.add (K.mul u.b u.c) (K.neg (K.mul u.a u.d))),
   K.mul (two K) (K.add (K.mul u.b u.d) (K.mul u.a u.c)),
   K.mul (two K) (K.add (K.mul u.b u.c) (K.mul u.a u.d)),
   K.add (K.add (K.mul u.a u.a) (K.neg (K.mul u.b u.b))) (K.add (K.mul u.c u.c) (K.neg (K.mul u.d u.d))),
   K.mul (two K) (K.add (K.mul u.c u.d) (K.neg (K.mul u.a u.b))),
   K.mul (two K) (K.add (K.mul u.b u.d) (K.neg (K.mul u.a u.c))),
   K.mul (two K) (K.add (K.mul u.c u.d) (K.mul u.a u.b)),
   K.add (K.add (K.mul u.a u.a) (K.neg (K.mul u.b u.b))) (K.add (K.neg (K.mul u.c u.c)) (K.mul u.d u.d))⟩

def mm3 (P Q : M3 R) : M3 R :=
  ⟨K.add (K.add (K.mul P.r11 Q.r11) (K.mul P.r12 Q.r21)) (K.mul P.r13 Q.r31),
   K.add (K.add (K.mul P.r11 Q.r12) (K.mul P.r12 Q.r22)) (K.mul P.r13 Q.r32),
   K.add (K.add (K.mul P.r11 Q.r13) (K.mul P.r12 Q.r23)) (K.mul P.r13 Q.r33),
   K.add (K.add (K.mul P.r21 Q.r11) (K.mul P.r22 Q.r21)) (K.mul P.r23 Q.r31),
   K.add (K.add (K.mul P.r21 Q.r12) (K.mul P.r22 Q.r22)) (K.mul P.r23 Q.r32),
   K.add (K.add (K.mul P.r21 Q.r13) (K.mul P.r22 Q.r23)) (K.mul P.r23 Q.r33),
   K.add (K.add (K.mul P.r31 Q.r11) (K.mul P.r32 Q.r21)) (K.mul P.r33 Q.r31),
   K.add (K.add (K.mul P.r31 Q.r12) (K.mul P.r32 Q.r22)) (K.mul P.r33 Q.r32),
   K.add (K.add (K.mul P.r31 Q.r13) (K.mul P.r32 Q.r23)) (K.mul P.r33 Q.r33)⟩

def tr3 (P : M3 R) : M3 R := ⟨P.r11, P.r21, P.r31, P.r12, P.r22, P.r32, P.r13, P.r23, P.r33⟩

def sc3 (s : R) : M3 R := ⟨s, K.zero, K.zero, K.zero, s, K.zero, K.zero, K.zero, s⟩

def det3 (P : M3 R) : R :=
  K.add (K.add (K.mul P.r11 (K.add (K.mul P.r22 P.r33) (K.neg (K.mul P.r23 P.r32))))
    (K.neg (K.mul P.r12 (K.add (K.mul P.r21 P.r33) (K.neg (K.mul P.r23 P.r31))))))
    (K.mul P.r13 (K.add (K.mul P.r21 P.r32) (K.neg (K.mul P.r22 P.r31))))

theorem act_pure : ∀ (u : Q4 R) (x y z : R), act K u ⟨K.zero, x, y, z⟩ =
    ⟨K.zero, K.add (K.add (K.mul (rot3 K u).r11 x) (K.mul (rot3 K u).r12 y)) (K.mul (rot3 K u).r13 z),
     K.add (K.add (K.mul (rot3 K u).r21 x) (K.mul (rot3 K u).r22 y)) (K.mul (rot3 K u).r23 z),
     K.add (K.add (K.mul (rot3 K u).r31 x) (K.mul (rot3 K u).r32 y)) (K.mul (rot3 K u).r33 z)⟩
  | ⟨a, b, c, d⟩, x, y, z => by
    apply q4_ext <;> (simp only [act, hconj, hmul, hmulG, rot3, two]; lib_ring)

theorem rot3_orth : ∀ u : Q4 R, mm3 K (tr3 (rot3 K u)) (rot3 K u) = sc3 K (K.mul (hnorm K u) (hnorm K u))
  | ⟨a, b, c, d⟩ => by
    apply m3_ext <;> (simp only [mm3, tr3, rot3, sc3, hnorm, two]; lib_ring)

theorem det_rot3 : ∀ u : Q4 R, det3 K (rot3 K u) = K.mul (hnorm K u) (K.mul (hnorm K u) (hnorm K u))
  | ⟨a, b, c, d⟩ => by
    simp only [det3, rot3, hnorm, two]; lib_ring

theorem rot3_one : rot3 K (hone K) = sc3 K K.one := by
  apply m3_ext <;> (simp only [rot3, hone, sc3, two]; lib_ring)

theorem rot3_neg : ∀ u : Q4 R, rot3 K (hneg K u) = rot3 K u
  | ⟨a, b, c, d⟩ => by
    apply m3_ext <;> (simp only [rot3, hneg]; lib_ring)

theorem rot3_mul : ∀ u v : Q4 R, rot3 K (hmul K u v) = mm3 K (rot3 K u) (rot3 K v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    apply m3_ext <;> (simp only [rot3, mm3, hmul, hmulG, two]; lib_ring)

end LibHamRot3

#print axioms LibHamRot3.m3_ext
#print axioms LibHamRot3.act_pure
#print axioms LibHamRot3.rot3_orth
#print axioms LibHamRot3.det_rot3
#print axioms LibHamRot3.rot3_one
#print axioms LibHamRot3.rot3_neg
#print axioms LibHamRot3.rot3_mul

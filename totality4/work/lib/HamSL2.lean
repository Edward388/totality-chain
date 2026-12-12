/-
  lib/HamSL2.lean — T46 shared library: the unit quaternions and SL_2 under the splitting φ of lib/HamSplit
  (any commutative ring; x² + y² = −1 only where stated):
    hnorm u        a² + b² + c² + d²
    phi_conj       φ(ū) = adj φ(u)         (adj [[p, q], [r, s]] = [[s, −q], [−r, p]])
    tr_phi         tr φ(u) = 2a
    hnorm_mul      N(u v) = N(u) N(v)      (Euler's four-square identity for hmul)
    hmul_assoc     (u v) w = u (v w)
    conj_hmul      ū u = N(u) · 1
    unit_inv       N(u) = 1 ⇒ u ū = 1 ∧ ū u = 1
    unit_sl2       x² + y² = −1, N(u) = 1 ⇒ det φ(u) = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamSplitInj

namespace LibHamSL2
open DetChain LibRing LibHamSplit LibHamSplitInj

variable {R : Type} (K : CRing R)

def hnorm (u : Q4 R) : R := K.add (K.add (K.mul u.a u.a) (K.mul u.b u.b)) (K.add (K.mul u.c u.c) (K.mul u.d u.d))

def adj2 (P : M2 R) : M2 R := ⟨P.m11, K.neg P.m01, K.neg P.m10, P.m00⟩

def tr2 (P : M2 R) : R := K.add P.m00 P.m11

def hone : Q4 R := ⟨K.one, K.zero, K.zero, K.zero⟩

theorem phi_conj (x y : R) : ∀ u : Q4 R, phi K x y (hconj K u) = adj2 K (phi K x y u)
  | ⟨a, b, c, d⟩ => by
    apply m2_ext
    · show K.add a (K.add (K.mul (K.neg c) x) (K.mul (K.neg d) y)) = K.add a (K.neg (K.add (K.mul c x) (K.mul d y))); lib_ring
    · show K.add (K.neg b) (K.add (K.mul (K.neg c) y) (K.neg (K.mul (K.neg d) x))) = K.neg (K.add b (K.add (K.mul c y) (K.neg (K.mul d x)))); lib_ring
    · show K.add (K.neg (K.neg b)) (K.add (K.mul (K.neg c) y) (K.neg (K.mul (K.neg d) x))) = K.neg (K.add (K.neg b) (K.add (K.mul c y) (K.neg (K.mul d x)))); lib_ring
    · show K.add a (K.neg (K.add (K.mul (K.neg c) x) (K.mul (K.neg d) y))) = K.add a (K.add (K.mul c x) (K.mul d y)); lib_ring

theorem tr_phi (x y : R) : ∀ u : Q4 R, tr2 K (phi K x y u) = K.add u.a u.a
  | ⟨a, b, c, d⟩ => by
    show K.add (K.add a (K.add (K.mul c x) (K.mul d y))) (K.add a (K.neg (K.add (K.mul c x) (K.mul d y)))) = K.add a a; lib_ring

theorem hnorm_mul : ∀ u v : Q4 R, hnorm K (hmul K u v) = K.mul (hnorm K u) (hnorm K v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    simp only [hnorm, hmul, hmulG]; lib_ring

theorem hmul_assoc : ∀ u v w : Q4 R, hmul K (hmul K u v) w = hmul K u (hmul K v w)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩ => by
    apply q4_ext <;> (simp only [hmul, hmulG]; lib_ring)

theorem conj_hmul : ∀ u : Q4 R, hmul K (hconj K u) u = ⟨hnorm K u, K.zero, K.zero, K.zero⟩
  | ⟨a, b, c, d⟩ => by
    apply q4_ext
    · show K.add (K.add (K.mul a a) (K.neg (K.mul (K.neg b) b))) (K.add (K.mul (K.neg K.one) (K.mul (K.neg c) c)) (K.mul (K.neg K.one) (K.mul (K.neg d) d)))
        = K.add (K.add (K.mul a a) (K.mul b b)) (K.add (K.mul c c) (K.mul d d)); lib_ring
    · show K.add (K.add (K.mul a b) (K.mul (K.neg b) a)) (K.add (K.neg (K.mul (K.neg K.one) (K.mul (K.neg c) d))) (K.mul (K.neg K.one) (K.mul (K.neg d) c))) = K.zero; lib_ring
    · show K.add (K.add (K.mul a c) (K.mul (K.neg c) a)) (K.add (K.neg (K.mul (K.neg b) d)) (K.mul (K.neg d) b)) = K.zero; lib_ring
    · show K.add (K.add (K.mul a d) (K.mul (K.neg d) a)) (K.add (K.mul (K.neg b) c) (K.neg (K.mul (K.neg c) b))) = K.zero; lib_ring

theorem unit_inv (u : Q4 R) (h : hnorm K u = K.one) :
    hmul K u (hconj K u) = hone K ∧ hmul K (hconj K u) u = hone K := by
  refine ⟨?_, ?_⟩
  · rw [hmul_conj]; show (⟨hnorm K u, K.zero, K.zero, K.zero⟩ : Q4 R) = hone K; rw [h]; rfl
  · rw [conj_hmul, h]; rfl

theorem unit_sl2 (x y : R) (hxy : K.add (K.mul x x) (K.mul y y) = K.neg K.one) (u : Q4 R) (h : hnorm K u = K.one) :
    det2 K (phi K x y u) = K.one := by
  rw [det_phi K x y hxy u]; exact h

end LibHamSL2

#print axioms LibHamSL2.phi_conj
#print axioms LibHamSL2.tr_phi
#print axioms LibHamSL2.hnorm_mul
#print axioms LibHamSL2.hmul_assoc
#print axioms LibHamSL2.conj_hmul
#print axioms LibHamSL2.unit_inv
#print axioms LibHamSL2.unit_sl2

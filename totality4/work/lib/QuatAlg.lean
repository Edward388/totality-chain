/-
  lib/QuatAlg.lean — T46 shared library: the quaternion algebra (α, β) over a commutative ring
  (basis 1, i, j, k = i j with i² = α, j² = β, i j = −j i; Q4 of lib/HamSplit as the carrier):
    qmulAB α β         (a1, b1, c1, d1)(a2, b2, c2, d2)
    qmulAB_assoc       associativity
    nrmAB              reduced norm a² − α b² − β c² + α β d²
    nrmAB_mul          N(u v) = N(u) N(v)
    qconjAB_mul        u ū = N(u) · 1
    ham_eq             (−1, −1) is the Hamilton product of lib/HamSplit
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HamIso

namespace LibQuatAlg
open DetChain LibRing LibHamSplit LibHamSplitInj

variable {R : Type} (K : CRing R)

def qmulAB (α β : R) (u v : Q4 R) : Q4 R :=
  ⟨K.add (K.add (K.mul u.a v.a) (K.mul α (K.mul u.b v.b))) (K.add (K.mul β (K.mul u.c v.c)) (K.neg (K.mul (K.mul α β) (K.mul u.d v.d)))),
   K.add (K.add (K.mul u.a v.b) (K.mul u.b v.a)) (K.add (K.neg (K.mul β (K.mul u.c v.d))) (K.mul β (K.mul u.d v.c))),
   K.add (K.add (K.mul u.a v.c) (K.mul u.c v.a)) (K.add (K.mul α (K.mul u.b v.d)) (K.neg (K.mul α (K.mul u.d v.b)))),
   K.add (K.add (K.mul u.a v.d) (K.mul u.d v.a)) (K.add (K.mul u.b v.c) (K.neg (K.mul u.c v.b)))⟩

def nrmAB (α β : R) (u : Q4 R) : R :=
  K.add (K.add (K.mul u.a u.a) (K.neg (K.mul α (K.mul u.b u.b))))
    (K.add (K.neg (K.mul β (K.mul u.c u.c))) (K.mul (K.mul α β) (K.mul u.d u.d)))

theorem qmulAB_assoc (α β : R) : ∀ u v w : Q4 R,
    qmulAB K α β (qmulAB K α β u v) w = qmulAB K α β u (qmulAB K α β v w)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩, ⟨a3, b3, c3, d3⟩ => by
    apply q4_ext <;> (simp only [qmulAB]; lib_ring)

theorem nrmAB_mul (α β : R) : ∀ u v : Q4 R, nrmAB K α β (qmulAB K α β u v) = K.mul (nrmAB K α β u) (nrmAB K α β v)
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ => by
    simp only [nrmAB, qmulAB]; lib_ring

theorem qconjAB_mul (α β : R) : ∀ u : Q4 R,
    qmulAB K α β u (hconj K u) = ⟨nrmAB K α β u, K.zero, K.zero, K.zero⟩
  | ⟨a, b, c, d⟩ => by
    apply q4_ext <;> (simp only [qmulAB, hconj, nrmAB]; lib_ring)

theorem ham_eq (u v : Q4 R) : qmulAB K (K.neg K.one) (K.neg K.one) u v = hmul K u v := by
  apply q4_ext <;> (dsimp only [qmulAB, hmul, hmulG]; try lib_ring)

end LibQuatAlg

#print axioms LibQuatAlg.qmulAB_assoc
#print axioms LibQuatAlg.nrmAB_mul
#print axioms LibQuatAlg.qconjAB_mul
#print axioms LibQuatAlg.ham_eq

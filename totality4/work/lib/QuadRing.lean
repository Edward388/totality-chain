/-
  lib/QuadRing — the quadratic extension ring R[√n] = R × R of a commutative ring, without lang.Frobenius.

  Requested by agent3 (T45C-c5, SU(2) Haar invariance): the ring structure of lang/Quad (agent1, totality) lifted
  to the shared library with import lib.RingTac only, plus the embedding c ↦ (c, 0) as a ring map.
    quad                    the ring R × R with (a, b)(c, d) = (ac + n bd, ad + bc)
    qconj, qnorm            conjugation and norm a² − n b²; norm_mul, conj_mul, mul_self_norm
    emb_add, emb_mul, emb_neg, emb_zero, emb_one    the embedding R → R[√n] preserves the ring operations
    emb_sqrt_sq             (0, 1)² = (n, 0)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace LibQuadRing

variable {R : Type} (K : DetChain.CRing R) (n : R)

def qmul (x y : R × R) : R × R := (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2)), K.add (K.mul x.1 y.2) (K.mul x.2 y.1))

theorem qmul_assoc (a b c : R × R) : qmul K n (qmul K n a b) c = qmul K n a (qmul K n b c) := by
  apply Prod.ext
  · show K.add (K.mul (K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2))) c.1) (K.mul n (K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) c.2)) = K.add (K.mul a.1 (K.add (K.mul b.1 c.1) (K.mul n (K.mul b.2 c.2)))) (K.mul n (K.mul a.2 (K.add (K.mul b.1 c.2) (K.mul b.2 c.1))))
    lib_ring
  · show K.add (K.mul (K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2))) c.2) (K.mul (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) c.1) = K.add (K.mul a.1 (K.add (K.mul b.1 c.2) (K.mul b.2 c.1))) (K.mul a.2 (K.add (K.mul b.1 c.1) (K.mul n (K.mul b.2 c.2))))
    lib_ring

theorem qmul_comm (a b : R × R) : qmul K n a b = qmul K n b a := by
  apply Prod.ext
  · show K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2)) = K.add (K.mul b.1 a.1) (K.mul n (K.mul b.2 a.2))
    lib_ring
  · show K.add (K.mul a.1 b.2) (K.mul a.2 b.1) = K.add (K.mul b.1 a.2) (K.mul b.2 a.1)
    lib_ring

theorem qone_mul (a : R × R) : qmul K n (K.one, K.zero) a = a := by
  apply Prod.ext
  · show K.add (K.mul K.one a.1) (K.mul n (K.mul K.zero a.2)) = a.1
    lib_ring
  · show K.add (K.mul K.one a.2) (K.mul K.zero a.1) = a.2
    lib_ring

theorem qdistrib (a b c : R × R) :
    qmul K n a (K.add b.1 c.1, K.add b.2 c.2) = (K.add (qmul K n a b).1 (qmul K n a c).1, K.add (qmul K n a b).2 (qmul K n a c).2) := by
  apply Prod.ext
  · show K.add (K.mul a.1 (K.add b.1 c.1)) (K.mul n (K.mul a.2 (K.add b.2 c.2))) = K.add (K.add (K.mul a.1 b.1) (K.mul n (K.mul a.2 b.2))) (K.add (K.mul a.1 c.1) (K.mul n (K.mul a.2 c.2)))
    lib_ring
  · show K.add (K.mul a.1 (K.add b.2 c.2)) (K.mul a.2 (K.add b.1 c.1)) = K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.add (K.mul a.1 c.2) (K.mul a.2 c.1))
    lib_ring

def quad : DetChain.CRing (R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2 y.2)
  mul := qmul K n
  neg := fun x => (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun _ _ _ => Prod.ext (K.add_assoc _ _ _) (K.add_assoc _ _ _)
  add_comm := fun _ _ => Prod.ext (K.add_comm _ _) (K.add_comm _ _)
  zero_add := fun _ => Prod.ext (K.zero_add _) (K.zero_add _)
  add_neg := fun _ => Prod.ext (K.add_neg _) (K.add_neg _)
  mul_assoc := qmul_assoc K n
  mul_comm := qmul_comm K n
  one_mul := qone_mul K n
  distrib := qdistrib K n

def qconj (x : R × R) : R × R := (x.1, K.neg x.2)
def qnorm (x : R × R) : R := K.add (K.mul x.1 x.1) (K.neg (K.mul n (K.mul x.2 x.2)))

theorem norm_mul (x y : R × R) : qnorm K n ((quad K n).mul x y) = K.mul (qnorm K n x) (qnorm K n y) := by
  show K.add (K.mul (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))) (K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2))))
      (K.neg (K.mul n (K.mul (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)))))
    = K.mul (K.add (K.mul x.1 x.1) (K.neg (K.mul n (K.mul x.2 x.2)))) (K.add (K.mul y.1 y.1) (K.neg (K.mul n (K.mul y.2 y.2))))
  lib_ring

theorem conj_mul (x y : R × R) : qconj K ((quad K n).mul x y) = (quad K n).mul (qconj K x) (qconj K y) := by
  apply Prod.ext
  · show K.add (K.mul x.1 y.1) (K.mul n (K.mul x.2 y.2)) = K.add (K.mul x.1 y.1) (K.mul n (K.mul (K.neg x.2) (K.neg y.2)))
    lib_ring
  · show K.neg (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) = K.add (K.mul x.1 (K.neg y.2)) (K.mul (K.neg x.2) y.1)
    lib_ring

theorem mul_self_norm (x : R × R) : (quad K n).mul x (qconj K x) = (qnorm K n x, K.zero) := by
  apply Prod.ext
  · show K.add (K.mul x.1 x.1) (K.mul n (K.mul x.2 (K.neg x.2))) = K.add (K.mul x.1 x.1) (K.neg (K.mul n (K.mul x.2 x.2)))
    lib_ring
  · show K.add (K.mul x.1 (K.neg x.2)) (K.mul x.2 x.1) = K.zero
    lib_ring

/-- The embedding `c ↦ (c, 0)`. -/
def emb (c : R) : R × R := (c, K.zero)

theorem emb_add (a b : R) : emb K (K.add a b) = (quad K n).add (emb K a) (emb K b) := by
  apply Prod.ext
  · show K.add a b = K.add a b
    rfl
  · show K.zero = K.add K.zero K.zero
    lib_ring

theorem emb_mul (a b : R) : emb K (K.mul a b) = (quad K n).mul (emb K a) (emb K b) := by
  apply Prod.ext
  · show K.mul a b = K.add (K.mul a b) (K.mul n (K.mul K.zero K.zero))
    lib_ring
  · show K.zero = K.add (K.mul a K.zero) (K.mul K.zero b)
    lib_ring

theorem emb_neg (a : R) : emb K (K.neg a) = (quad K n).neg (emb K a) := by
  apply Prod.ext
  · show K.neg a = K.neg a
    rfl
  · show K.zero = K.neg K.zero
    lib_ring

theorem emb_zero : emb K K.zero = (quad K n).zero := rfl

theorem emb_one : emb K K.one = (quad K n).one := rfl

/-- `(√n)² = n`. -/
theorem emb_sqrt_sq : (quad K n).mul (K.zero, K.one) (K.zero, K.one) = emb K n := by
  apply Prod.ext
  · show K.add (K.mul K.zero K.zero) (K.mul n (K.mul K.one K.one)) = n
    lib_ring
  · show K.add (K.mul K.zero K.one) (K.mul K.one K.zero) = K.zero
    lib_ring

end LibQuadRing

#print axioms LibQuadRing.qmul_assoc
#print axioms LibQuadRing.qmul_comm
#print axioms LibQuadRing.qone_mul
#print axioms LibQuadRing.qdistrib
#print axioms LibQuadRing.norm_mul
#print axioms LibQuadRing.conj_mul
#print axioms LibQuadRing.mul_self_norm
#print axioms LibQuadRing.emb_add
#print axioms LibQuadRing.emb_mul
#print axioms LibQuadRing.emb_neg
#print axioms LibQuadRing.emb_zero
#print axioms LibQuadRing.emb_one
#print axioms LibQuadRing.emb_sqrt_sq

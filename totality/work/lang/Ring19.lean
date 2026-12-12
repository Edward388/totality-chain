/-
  lang/Ring19 — T48/T50, cycle 656: the ring K[θ] = K[x]/(x² − x + 5) over any commutative ring K (for K = ℤ: the ring of integers
  ℤ[(1 + √−19)/2] of ℚ(√−19), a PID that is not norm-Euclidean).  (a + bθ)(c + dθ) = (ac − 5bd) + (ad + bc + bd)θ.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace Ring19

variable {R : Type} (K : DetChain.CRing R)

def r19mul (x y : R × R) : R × R :=
  ((K.add (K.mul x.1 y.1) (K.neg (K.add (K.add (K.add (K.add (K.mul x.2 y.2) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)))), (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul x.2 y.2)))

theorem r19_assoc (a b e : R × R) : r19mul K (r19mul K a b) e = r19mul K a (r19mul K b e) := by
  apply Prod.ext
  · show (K.add (K.mul (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) e.1) (K.neg (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)))) = (K.add (K.mul a.1 (K.add (K.mul b.1 e.1) (K.neg (K.add (K.add (K.add (K.add (K.mul b.2 e.2) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2))))) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))))))
    lib_ring
  · show (K.add (K.add (K.mul (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) e.2) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.1)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) = (K.add (K.add (K.mul a.1 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))) (K.mul a.2 (K.add (K.mul b.1 e.1) (K.neg (K.add (K.add (K.add (K.add (K.mul b.2 e.2) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)))))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))))
    lib_ring

theorem r19_comm (a b : R × R) : r19mul K a b = r19mul K b a := by
  apply Prod.ext
  · show (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) = (K.add (K.mul b.1 a.1) (K.neg (K.add (K.add (K.add (K.add (K.mul b.2 a.2) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2))))
    lib_ring
  · show (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) = (K.add (K.add (K.mul b.1 a.2) (K.mul b.2 a.1)) (K.mul b.2 a.2))
    lib_ring

theorem r19_one (a : R × R) : r19mul K (K.one, K.zero) a = a := by
  apply Prod.ext
  · show (K.add (K.mul K.one a.1) (K.neg (K.add (K.add (K.add (K.add (K.mul K.zero a.2) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)))) = a.1
    lib_ring
  · show (K.add (K.add (K.mul K.one a.2) (K.mul K.zero a.1)) (K.mul K.zero a.2)) = a.2
    lib_ring

theorem r19_distrib (a b e : R × R) :
    r19mul K a (K.add b.1 e.1, K.add b.2 e.2) = (K.add (r19mul K a b).1 (r19mul K a e).1, K.add (r19mul K a b).2 (r19mul K a e).2) := by
  apply Prod.ext
  · show (K.add (K.mul a.1 (K.add b.1 e.1)) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 (K.add b.2 e.2)) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))))) = (K.add (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) (K.add (K.mul a.1 e.1) (K.neg (K.add (K.add (K.add (K.add (K.mul a.2 e.2) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)))))
    lib_ring
  · show (K.add (K.add (K.mul a.1 (K.add b.2 e.2)) (K.mul a.2 (K.add b.1 e.1))) (K.mul a.2 (K.add b.2 e.2))) = (K.add (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) (K.add (K.add (K.mul a.1 e.2) (K.mul a.2 e.1)) (K.mul a.2 e.2)))
    lib_ring

/-- **K[θ], θ² = θ − 5, as a commutative ring.** -/
def ring19 : DetChain.CRing (R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2 y.2)
  mul := r19mul K
  neg := fun x => (K.neg x.1, K.neg x.2)
  zero := (K.zero, K.zero)
  one := (K.one, K.zero)
  add_assoc := fun a b c => by
    apply Prod.ext
    · exact K.add_assoc a.1 b.1 c.1
    · exact K.add_assoc a.2 b.2 c.2
  add_comm := fun a b => by
    apply Prod.ext
    · exact K.add_comm a.1 b.1
    · exact K.add_comm a.2 b.2
  zero_add := fun a => by
    apply Prod.ext
    · exact K.zero_add a.1
    · exact K.zero_add a.2
  add_neg := fun a => by
    apply Prod.ext
    · exact K.add_neg a.1
    · exact K.add_neg a.2
  mul_assoc := r19_assoc K
  mul_comm := r19_comm K
  one_mul := r19_one K
  distrib := r19_distrib K

end Ring19

#print axioms Ring19.r19_assoc
#print axioms Ring19.r19_comm
#print axioms Ring19.r19_one
#print axioms Ring19.r19_distrib
#print axioms Ring19.ring19

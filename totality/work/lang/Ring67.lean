/-
  lang/Ring67 — T48/T50: the ring K[θ] = K[x]/(x² − x + 17) (for K = ℤ: the integers of ℚ(√−67)).
  (a + bθ)(c + dθ) = (ac − 17bd) + (ad + bc + bd)θ.  (Show-expansions generated.)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lib.RingTac

namespace Ring67

variable {R : Type} (K : DetChain.CRing R)

def rmul (x y : R × R) : R × R :=
  ((K.add (K.mul x.1 y.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul x.2 y.2) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)) (K.mul x.2 y.2)))), (K.add (K.add (K.mul x.1 y.2) (K.mul x.2 y.1)) (K.mul x.2 y.2)))

theorem r_assoc (a b e : R × R) : rmul K (rmul K a b) e = rmul K a (rmul K b e) := by
  apply Prod.ext
  · show (K.add (K.mul (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) e.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)))) = (K.add (K.mul a.1 (K.add (K.mul b.1 e.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul b.2 e.2) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2))))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2)))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))))))
    lib_ring
  · show (K.add (K.add (K.mul (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) e.2) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.1)) (K.mul (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) e.2)) = (K.add (K.add (K.mul a.1 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))) (K.mul a.2 (K.add (K.mul b.1 e.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul b.2 e.2) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)) (K.mul b.2 e.2)))))) (K.mul a.2 (K.add (K.add (K.mul b.1 e.2) (K.mul b.2 e.1)) (K.mul b.2 e.2))))
    lib_ring

theorem r_comm (a b : R × R) : rmul K a b = rmul K b a := by
  apply Prod.ext
  · show (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) = (K.add (K.mul b.1 a.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul b.2 a.2) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2)) (K.mul b.2 a.2))))
    lib_ring
  · show (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) = (K.add (K.add (K.mul b.1 a.2) (K.mul b.2 a.1)) (K.mul b.2 a.2))
    lib_ring

theorem r_one (a : R × R) : rmul K (K.one, K.zero) a = a := by
  apply Prod.ext
  · show (K.add (K.mul K.one a.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul K.zero a.2) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)) (K.mul K.zero a.2)))) = a.1
    lib_ring
  · show (K.add (K.add (K.mul K.one a.2) (K.mul K.zero a.1)) (K.mul K.zero a.2)) = a.2
    lib_ring

theorem r_distrib (a b e : R × R) :
    rmul K a (K.add b.1 e.1, K.add b.2 e.2) = (K.add (rmul K a b).1 (rmul K a e).1, K.add (rmul K a b).2 (rmul K a e).2) := by
  apply Prod.ext
  · show (K.add (K.mul a.1 (K.add b.1 e.1)) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 (K.add b.2 e.2)) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))) (K.mul a.2 (K.add b.2 e.2))))) = (K.add (K.add (K.mul a.1 b.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 b.2) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)) (K.mul a.2 b.2)))) (K.add (K.mul a.1 e.1) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul a.2 e.2) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)) (K.mul a.2 e.2)))))
    lib_ring
  · show (K.add (K.add (K.mul a.1 (K.add b.2 e.2)) (K.mul a.2 (K.add b.1 e.1))) (K.mul a.2 (K.add b.2 e.2))) = (K.add (K.add (K.add (K.mul a.1 b.2) (K.mul a.2 b.1)) (K.mul a.2 b.2)) (K.add (K.add (K.mul a.1 e.2) (K.mul a.2 e.1)) (K.mul a.2 e.2)))
    lib_ring

def ring67 : DetChain.CRing (R × R) where
  add := fun x y => (K.add x.1 y.1, K.add x.2 y.2)
  mul := rmul K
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
  mul_assoc := r_assoc K
  mul_comm := r_comm K
  one_mul := r_one K
  distrib := r_distrib K

end Ring67

#print axioms Ring67.r_assoc
#print axioms Ring67.r_comm
#print axioms Ring67.r_one
#print axioms Ring67.r_distrib
#print axioms Ring67.ring67

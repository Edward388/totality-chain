/-
  lib/NewtonTri5.lean — T46 shared library, cycle 538 (G214): Newton k = 5 (general n).

  Any commutative ring, t : Nat → R, esym5 n = (e₁, …, e₅) (update of Π(1 − t_i x)):
    newton5_gen   p₅ = e₁⁵ − 5e₁³e₂ + 5e₁e₂² + 5e₁²e₃ − 5e₂e₃ − 5e₁e₄ + 5e₅     (p₅ = Σ_{i<n} t_i⁵)
  (induction on n, lib_ring; NewtonTri.ps.)
  Lean 4 core only, no axioms.
-/
import lib.Tri2Satake

namespace LibNewtonTri5
open DetChain LibRing LibNewtonTri

variable {R : Type} (K : CRing R) (t : Nat → R)

def esym5 : Nat → R × R × R × R × R
  | 0 => (K.zero, K.zero, K.zero, K.zero, K.zero)
  | n + 1 => (K.add (esym5 n).1 (t n), K.add (esym5 n).2.1 (K.mul (t n) (esym5 n).1),
      K.add (esym5 n).2.2.1 (K.mul (t n) (esym5 n).2.1), K.add (esym5 n).2.2.2.1 (K.mul (t n) (esym5 n).2.2.1),
      K.add (esym5 n).2.2.2.2 (K.mul (t n) (esym5 n).2.2.2.1))

/-- **p₅ = e₁⁵ − 5e₁³e₂ + 5e₁e₂² + 5e₁²e₃ − 5e₂e₃ − 5e₁e₄ + 5e₅.** -/
theorem newton5_gen : ∀ n, ps K t 5 n = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (esym5 K t n).1 (esym5 K t n).1) (esym5 K t n).1) (esym5 K t n).1) (esym5 K t n).1) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (esym5 K t n).1) (esym5 K t n).1) (esym5 K t n).1) (esym5 K t n).2.1))) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (esym5 K t n).1) (esym5 K t n).2.1) (esym5 K t n).2.1)) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (esym5 K t n).1) (esym5 K t n).1) (esym5 K t n).2.2.1)) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (esym5 K t n).2.1) (esym5 K t n).2.2.1))) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (esym5 K t n).1) (esym5 K t n).2.2.2.1))) (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (esym5 K t n).2.2.2.2))
  | 0 => by
    show K.zero = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul K.zero K.zero) K.zero) K.zero) K.zero) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) K.zero) K.zero) K.zero) K.zero))) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) K.zero) K.zero) K.zero)) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) K.zero) K.zero) K.zero)) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) K.zero) K.zero))) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) K.zero) K.zero))) (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) K.zero))
    lib_ring
  | n + 1 => by
    have h := newton5_gen n
    have e0 : ps K t 5 (n + 1) = K.add (ps K t 5 n) (K.mul (K.mul (K.mul (K.mul (K.mul K.one (t n)) (t n)) (t n)) (t n)) (t n)) := rfl
    have f : esym5 K t (n + 1) = (K.add (esym5 K t n).1 (t n), K.add (esym5 K t n).2.1 (K.mul (t n) (esym5 K t n).1),
      K.add (esym5 K t n).2.2.1 (K.mul (t n) (esym5 K t n).2.1), K.add (esym5 K t n).2.2.2.1 (K.mul (t n) (esym5 K t n).2.2.1),
      K.add (esym5 K t n).2.2.2.2 (K.mul (t n) (esym5 K t n).2.2.2.1)) := rfl
    rw [e0, h, f]
    generalize (esym5 K t n).1 = a
    generalize (esym5 K t n).2.1 = b
    generalize (esym5 K t n).2.2.1 = c
    generalize (esym5 K t n).2.2.2.1 = d
    generalize (esym5 K t n).2.2.2.2 = e
    generalize t n = u
    show K.add ((K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul a a) a) a) a) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) a) a) a) b))) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) a) b) b)) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) a) a) c)) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) b) c))) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) a) d))) (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) e))) (K.mul (K.mul (K.mul (K.mul (K.mul K.one u) u) u) u) u) = (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (K.mul (K.mul (K.mul (K.add a u) (K.add a u)) (K.add a u)) (K.add a u)) (K.add a u)) (K.neg (K.mul (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (K.add a u)) (K.add a u)) (K.add a u)) (K.add b (K.mul u a))))) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (K.add a u)) (K.add b (K.mul u a))) (K.add b (K.mul u a)))) (K.mul (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (K.add a u)) (K.add a u)) (K.add c (K.mul u b)))) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (K.add b (K.mul u a))) (K.add c (K.mul u b))))) (K.neg (K.mul (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (K.add a u)) (K.add d (K.mul u c))))) (K.mul (K.add (K.add (K.add K.one K.one) (K.add K.one K.one)) K.one) (K.add e (K.mul u d))))
    lib_ring

end LibNewtonTri5

#print axioms LibNewtonTri5.newton5_gen

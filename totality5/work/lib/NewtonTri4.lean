/-
  lib/NewtonTri4.lean — T46 shared library, cycle 527 (G196, G197): Newton k = 4 (general n) and elementary symmetric polynomials of an upper triangular 3×3 local factor.

  Any commutative ring, t : Nat → R, esym4 n = (e₁, e₂, e₃, e₄) (update of Π(1 − t_i x), e_k += t e_(k−1)):
    newton4_gen   p₄ = e₁⁴ − 4e₁²e₂ + 2e₂² + 4e₁e₃ − 4e₄                  (p₄ = Σ_{i<n} t_i⁴, all n)
    tri_euler3_e  T 3×3 upper triangular ⇒ det(I − xT) = 1 − e₁x + e₂x² − e₃x³ (t_i = T_ii)   (local factor ↔ trace dictionary)
  Lean 4 core only, no axioms.
-/
import lib.Sym3Tri

namespace LibNewtonTri4
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet LibCircDet LibEulerSum LibNewtonTri

variable {R : Type} (K : CRing R) (t : Nat → R)

def esym4 : Nat → R × R × R × R
  | 0 => (K.zero, K.zero, K.zero, K.zero)
  | n + 1 => (K.add (esym4 n).1 (t n), K.add (esym4 n).2.1 (K.mul (t n) (esym4 n).1),
      K.add (esym4 n).2.2.1 (K.mul (t n) (esym4 n).2.1), K.add (esym4 n).2.2.2 (K.mul (t n) (esym4 n).2.2.1))

/-- **p₄ = e₁⁴ − 4e₁²e₂ + 2e₂² + 4e₁e₃ − 4e₄** (all n). -/
theorem newton4_gen : ∀ n, ps K t 4 n = K.add (K.add (K.add (K.add (K.mul (K.mul (esym4 K t n).1 (esym4 K t n).1) (K.mul (esym4 K t n).1 (esym4 K t n).1)) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul (esym4 K t n).1 (esym4 K t n).1) (esym4 K t n).2.1)))) (K.mul (K.add K.one K.one) (K.mul (esym4 K t n).2.1 (esym4 K t n).2.1))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (esym4 K t n).1 (esym4 K t n).2.2.1))) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (esym4 K t n).2.2.2))
  | 0 => by
    show K.zero = K.add (K.add (K.add (K.add (K.mul (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul K.zero K.zero) K.zero)))) (K.mul (K.add K.one K.one) (K.mul K.zero K.zero))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul K.zero K.zero))) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) K.zero))
    lib_ring
  | n + 1 => by
    have h := newton4_gen n
    have e : ps K t 4 (n + 1) = K.add (ps K t 4 n) (K.mul (K.mul (K.mul (K.mul K.one (t n)) (t n)) (t n)) (t n)) := rfl
    have f : esym4 K t (n + 1) = (K.add (esym4 K t n).1 (t n), K.add (esym4 K t n).2.1 (K.mul (t n) (esym4 K t n).1),
      K.add (esym4 K t n).2.2.1 (K.mul (t n) (esym4 K t n).2.1), K.add (esym4 K t n).2.2.2 (K.mul (t n) (esym4 K t n).2.2.1)) := rfl
    rw [e, h, f]
    generalize (esym4 K t n).1 = a
    generalize (esym4 K t n).2.1 = b
    generalize (esym4 K t n).2.2.1 = c
    generalize (esym4 K t n).2.2.2 = d
    generalize t n = u
    show K.add (K.add (K.add (K.add (K.add (K.mul (K.mul a a) (K.mul a a)) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul a a) b)))) (K.mul (K.add K.one K.one) (K.mul b b))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a c))) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d))) (K.mul (K.mul (K.mul (K.mul K.one u) u) u) u) = K.add (K.add (K.add (K.add (K.mul (K.mul (K.add a u) (K.add a u)) (K.mul (K.add a u) (K.add a u))) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.mul (K.add a u) (K.add a u)) (K.add b (K.mul u a)))))) (K.mul (K.add K.one K.one) (K.mul (K.add b (K.mul u a)) (K.add b (K.mul u a))))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul (K.add a u) (K.add c (K.mul u b))))) (K.neg (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.add d (K.mul u c))))
    lib_ring

/-- **Upper triangular 3×3: det(I − xT) = 1 − e₁x + e₂x² − e₃x³.** -/
theorem tri_euler3_e (T : Nat → Nat → R) (x : R) (hT : ∀ i j, j < i → i < 3 → T i j = K.zero) :
    det K 3 (imx K T x)
      = K.add (K.add (K.add K.one (K.neg (K.mul (esym4 K (fun i => T i i) 3).1 x)))
          (K.mul (esym4 K (fun i => T i i) 3).2.1 (K.mul x x)))
          (K.neg (K.mul (esym4 K (fun i => T i i) 3).2.2.1 (K.mul (K.mul x x) x))) := by
  rw [LibTriEuler.tri_euler K T x 3 hT]
  show K.mul (K.add K.one (K.neg (K.mul (T 0 0) x))) (K.mul (K.add K.one (K.neg (K.mul (T 1 1) x)))
      (K.mul (K.add K.one (K.neg (K.mul (T 2 2) x))) K.one))
    = K.add (K.add (K.add K.one (K.neg (K.mul (K.add (K.add (K.add K.zero (T 0 0)) (T 1 1)) (T 2 2)) x))) (K.mul (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))) (K.mul (T 2 2) (K.add (K.add K.zero (T 0 0)) (T 1 1)))) (K.mul x x))) (K.neg (K.mul (K.add (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (K.mul (T 0 0) K.zero)))) (K.mul (T 2 2) (K.add (K.add K.zero (K.mul (T 0 0) K.zero)) (K.mul (T 1 1) (K.add K.zero (T 0 0)))))) (K.mul (K.mul x x) x)))
  lib_ring

end LibNewtonTri4

#print axioms LibNewtonTri4.newton4_gen
#print axioms LibNewtonTri4.tri_euler3_e

/-
  lib/NewtonTri.lean — T46 shared library, cycle 524 (G192): Newton identities for general n (k ≤ 3) and upper-triangular traces.

  Any commutative ring, t : Nat → R, elementary symmetric functions defined by updating the product Π(1 − t_i x) (esym n = (e₁, e₂, e₃)):
    e₁' = e₁ + t, e₂' = e₂ + t e₁, e₃' = e₃ + t e₂
    newton_gen   p₁ = e₁,  p₂ = e₁² − 2e₂,  p₃ = e₁³ − 3e₁e₂ + 3e₃     (p_k = Σ_{i<n} t_i^k = ps k n, all n)
    tri_newton   T upper triangular ⇒ tr T² = e₁² − 2e₂, tr T³ = e₁³ − 3e₁e₂ + 3e₃ (t_i = T_ii)
  (Induction on n, lib_ring; TriEuler.tri_psum.)
  Lean 4 core only, no axioms.
-/
import lib.KronTri

namespace LibNewtonTri
open DetChain LibRing LibSum LibSemi LibMat LibLegSum LibDet

variable {R : Type} (K : CRing R) (t : Nat → R)

def esym : Nat → R × R × R
  | 0 => (K.zero, K.zero, K.zero)
  | n + 1 => (K.add (esym n).1 (t n), K.add (esym n).2.1 (K.mul (t n) (esym n).1), K.add (esym n).2.2 (K.mul (t n) (esym n).2.1))

def ps (k : Nat) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (ps k n) (pw K (t n) k)

theorem ps_sum (k : Nat) : ∀ n, sum (toSemi K) (fun i => pw K (t i) k) (rng n) = ps K t k n
  | 0 => rfl
  | n + 1 => by rw [sum_rng_succ, ps_sum k n]; rfl

theorem newton_gen : ∀ n,
    ps K t 1 n = (esym K t n).1
    ∧ ps K t 2 n = K.add (K.mul (esym K t n).1 (esym K t n).1) (K.neg (K.mul (K.add K.one K.one) (esym K t n).2.1))
    ∧ ps K t 3 n = K.add (K.add (K.mul (K.mul (esym K t n).1 (esym K t n).1) (esym K t n).1)
        (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (esym K t n).1 (esym K t n).2.1))))
        (K.mul (K.add K.one (K.add K.one K.one)) (esym K t n).2.2)
  | 0 => by
    refine ⟨rfl, ?_, ?_⟩
    · show K.zero = K.add (K.mul K.zero K.zero) (K.neg (K.mul (K.add K.one K.one) K.zero)); lib_ring
    · show K.zero = K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero)
        (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul K.zero K.zero))))
        (K.mul (K.add K.one (K.add K.one K.one)) K.zero); lib_ring
  | n + 1 => by
    have ⟨h1, h2, h3⟩ := newton_gen n
    have e1 : ps K t 1 (n + 1) = K.add (ps K t 1 n) (K.mul K.one (t n)) := rfl
    have e2 : ps K t 2 (n + 1) = K.add (ps K t 2 n) (K.mul (K.mul K.one (t n)) (t n)) := rfl
    have e3 : ps K t 3 (n + 1) = K.add (ps K t 3 n) (K.mul (K.mul (K.mul K.one (t n)) (t n)) (t n)) := rfl
    have f : esym K t (n + 1) = (K.add (esym K t n).1 (t n), K.add (esym K t n).2.1 (K.mul (t n) (esym K t n).1),
        K.add (esym K t n).2.2 (K.mul (t n) (esym K t n).2.1)) := rfl
    rw [e1, e2, e3, h1, h2, h3, f]
    generalize (esym K t n).1 = a
    generalize (esym K t n).2.1 = b
    generalize (esym K t n).2.2 = c
    generalize t n = u
    refine ⟨?_, ?_, ?_⟩
    · show K.add a (K.mul K.one u) = K.add a u; lib_ring
    · show K.add (K.add (K.mul a a) (K.neg (K.mul (K.add K.one K.one) b))) (K.mul (K.mul K.one u) u) = K.add (K.mul (K.add a u) (K.add a u)) (K.neg (K.mul (K.add K.one K.one) (K.add b (K.mul u a)))); lib_ring
    · show K.add (K.add (K.add (K.mul (K.mul a a) a) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul a b)))) (K.mul (K.add K.one (K.add K.one K.one)) c)) (K.mul (K.mul (K.mul K.one u) u) u) = K.add (K.add (K.mul (K.mul (K.add a u) (K.add a u)) (K.add a u)) (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (K.add a u) (K.add b (K.mul u a)))))) (K.mul (K.add K.one (K.add K.one K.one)) (K.add c (K.mul u b))); lib_ring

/-- **Upper triangular T: tr T², tr T³ in terms of local factor coefficients.** -/
theorem tri_newton (n : Nat) (T : Nat → Nat → R) (hT : ∀ i j, j < i → i < n → T i j = K.zero) :
    trace (toSemi K) n (mpow (toSemi K) n T 2)
      = K.add (K.mul (esym K (fun i => T i i) n).1 (esym K (fun i => T i i) n).1)
          (K.neg (K.mul (K.add K.one K.one) (esym K (fun i => T i i) n).2.1))
    ∧ trace (toSemi K) n (mpow (toSemi K) n T 3)
      = K.add (K.add (K.mul (K.mul (esym K (fun i => T i i) n).1 (esym K (fun i => T i i) n).1) (esym K (fun i => T i i) n).1)
          (K.neg (K.mul (K.add K.one (K.add K.one K.one)) (K.mul (esym K (fun i => T i i) n).1 (esym K (fun i => T i i) n).2.1))))
          (K.mul (K.add K.one (K.add K.one K.one)) (esym K (fun i => T i i) n).2.2) := by
  have ⟨_, h2, h3⟩ := newton_gen K (fun i => T i i) n
  exact ⟨((LibTriEuler.tri_psum K T 2 n hT).trans (ps_sum K _ 2 n)).trans h2, ((LibTriEuler.tri_psum K T 3 n hT).trans (ps_sum K _ 3 n)).trans h3⟩

end LibNewtonTri

#print axioms LibNewtonTri.newton_gen
#print axioms LibNewtonTri.tri_newton

#print axioms LibNewtonTri.ps_sum

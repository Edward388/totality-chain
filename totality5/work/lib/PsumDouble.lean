/-
  lib/PsumDouble.lean — T46 shared library, cycle 468 (G133): doubling formula for power sums.

  Any commutative ring, s_k = Psum2.s t d k  (s_0 = 2, s_1 = t, s_{k+2} = t s_{k+1} − d s_k):
    inv        s_{k+1}² − t s_{k+1} s_k + d s_k² = (4d − t²) d^k
    double     s_{2k} = s_k² − 2 d^k,   s_{2k+1} = s_k s_{k+1} − t d^k
  (Root-free version of α^{2k} + β^{2k} = (α^k + β^k)² − 2(αβ)^k.)
  Lean 4 core only, no axioms.
-/
import lib.HeckeCassini

namespace LibPsumDouble
open DetChain LibRing LibPsum2

variable {R : Type} (K : CRing R) (t d : R)

theorem inv : ∀ k,
    K.add (K.add (K.mul (s K t d (k + 1)) (s K t d (k + 1))) (K.neg (K.mul t (K.mul (s K t d (k + 1)) (s K t d k)))))
      (K.mul d (K.mul (s K t d k) (s K t d k)))
    = K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d) (K.neg (K.mul t t))) (pw K d k)
  | 0 => by
    show K.add (K.add (K.mul t t) (K.neg (K.mul t (K.mul t (K.add K.one K.one))))) (K.mul d (K.mul (K.add K.one K.one) (K.add K.one K.one)))
      = K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d) (K.neg (K.mul t t))) K.one
    lib_ring
  | k + 1 => by
    have ih := inv k
    show K.add (K.add (K.mul (K.add (K.mul t (s K t d (k + 1))) (K.neg (K.mul d (s K t d k))))
        (K.add (K.mul t (s K t d (k + 1))) (K.neg (K.mul d (s K t d k)))))
        (K.neg (K.mul t (K.mul (K.add (K.mul t (s K t d (k + 1))) (K.neg (K.mul d (s K t d k)))) (s K t d (k + 1))))))
        (K.mul d (K.mul (s K t d (k + 1)) (s K t d (k + 1))))
      = K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d) (K.neg (K.mul t t))) (K.mul (pw K d k) d)
    rw [show K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d) (K.neg (K.mul t t))) (K.mul (pw K d k) d)
        = K.mul d (K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d) (K.neg (K.mul t t))) (pw K d k)) by lib_ring, ← ih]
    generalize s K t d (k + 1) = a
    generalize s K t d k = b
    lib_ring

/-- **s_{2k} = s_k² − 2d^k, s_{2k+1} = s_k s_{k+1} − t d^k.** -/
theorem double : ∀ k,
    s K t d (k + k) = K.add (K.mul (s K t d k) (s K t d k)) (K.neg (K.mul (K.add K.one K.one) (pw K d k)))
    ∧ s K t d (k + k + 1) = K.add (K.mul (s K t d k) (s K t d (k + 1))) (K.neg (K.mul t (pw K d k)))
  | 0 => ⟨by show K.add K.one K.one = K.add (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.neg (K.mul (K.add K.one K.one) K.one)); lib_ring,
      by show t = K.add (K.mul (K.add K.one K.one) t) (K.neg (K.mul t K.one)); lib_ring⟩
  | k + 1 => by
    have ⟨e0, e1⟩ := double k
    have hi := inv K t d k
    have hev : s K t d ((k + 1) + (k + 1)) = K.add (K.mul (s K t d (k + 1)) (s K t d (k + 1))) (K.neg (K.mul (K.add K.one K.one) (pw K d (k + 1)))) := by
      rw [show (k + 1) + (k + 1) = (k + k) + 2 by lib_nat]
      show K.add (K.mul t (s K t d (k + k + 1))) (K.neg (K.mul d (s K t d (k + k)))) = _
      rw [e0, e1]
      show _ = K.add (K.mul (s K t d (k + 1)) (s K t d (k + 1))) (K.neg (K.mul (K.add K.one K.one) (K.mul (pw K d k) d)))
      generalize hA : s K t d (k + 1) = a at hi ⊢
      generalize hB : s K t d k = b at hi ⊢
      generalize pw K d k = D at hi ⊢
      rw [show K.add (K.mul t (K.add (K.mul b a) (K.neg (K.mul t D)))) (K.neg (K.mul d (K.add (K.mul b b) (K.neg (K.mul (K.add K.one K.one) D)))))
          = K.add (K.add (K.mul a a) (K.neg (K.mul (K.add K.one K.one) (K.mul D d))))
            (K.neg (K.add (K.add (K.add (K.mul a a) (K.neg (K.mul t (K.mul a b)))) (K.mul d (K.mul b b)))
              (K.neg (K.mul (K.add (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) d) (K.neg (K.mul t t))) D)))) by lib_ring, hi]
      lib_ring
    refine ⟨hev, ?_⟩
    rw [show (k + 1) + (k + 1) + 1 = (k + k + 1) + 2 by lib_nat]
    show K.add (K.mul t (s K t d (k + k + 1 + 1))) (K.neg (K.mul d (s K t d (k + k + 1)))) = _
    rw [show k + k + 1 + 1 = (k + 1) + (k + 1) by lib_nat, hev, e1]
    show _ = K.add (K.mul (s K t d (k + 1)) (K.add (K.mul t (s K t d (k + 1))) (K.neg (K.mul d (s K t d k))))) (K.neg (K.mul t (K.mul (pw K d k) d)))
    rw [show pw K d (k + 1) = K.mul (pw K d k) d from rfl]
    generalize s K t d (k + 1) = a
    generalize s K t d k = b
    generalize pw K d k = D
    lib_ring

end LibPsumDouble

#print axioms LibPsumDouble.inv
#print axioms LibPsumDouble.double

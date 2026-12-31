/-
  lib/PsumMul.lean — T46 shared library, cycle 469 (G136): multiplication formula for power sums.

  any commutative ring, s_k = Psum2.s t d k:
    psum_mul    s_{n+r} s_n = s_{2n+r} + d^n s_r
  ((α^{n+r} + β^{n+r})(α^n + β^n) = α^{2n+r} + β^{2n+r} + (αβ)^n(α^r + β^r);
   all three terms satisfy the same recurrence in r → checked at r = 0, 1 (PsumDouble).)
  Lean 4 core only, no axioms.
-/
import lib.PsumDouble

namespace LibPsumMul
open DetChain LibRing LibPsum2

variable {R : Type} (K : CRing R) (t d : R) (n : Nat)

theorem aux : ∀ r,
    K.mul (s K t d (n + r)) (s K t d n) = K.add (s K t d (n + n + r)) (K.mul (pw K d n) (s K t d r))
    ∧ K.mul (s K t d (n + (r + 1))) (s K t d n) = K.add (s K t d (n + n + (r + 1))) (K.mul (pw K d n) (s K t d (r + 1)))
  | 0 => by
    have ⟨e0, e1⟩ := LibPsumDouble.double K t d n
    refine ⟨?_, ?_⟩
    · show K.mul (s K t d n) (s K t d n) = K.add (s K t d (n + n)) (K.mul (pw K d n) (K.add K.one K.one))
      rw [e0]; generalize s K t d n = a; generalize pw K d n = D; lib_ring
    · show K.mul (s K t d (n + 1)) (s K t d n) = K.add (s K t d (n + n + 1)) (K.mul (pw K d n) t)
      rw [e1]; generalize s K t d n = a; generalize s K t d (n + 1) = b; generalize pw K d n = D; lib_ring
  | r + 1 => by
    have ⟨h0, h1⟩ := aux r
    refine ⟨h1, ?_⟩
    show K.mul (K.add (K.mul t (s K t d (n + r + 1))) (K.neg (K.mul d (s K t d (n + r))))) (s K t d n)
      = K.add (K.add (K.mul t (s K t d (n + n + r + 1))) (K.neg (K.mul d (s K t d (n + n + r)))))
          (K.mul (pw K d n) (K.add (K.mul t (s K t d (r + 1))) (K.neg (K.mul d (s K t d r)))))
    have h1' : K.mul (s K t d (n + r + 1)) (s K t d n) = K.add (s K t d (n + n + r + 1)) (K.mul (pw K d n) (s K t d (r + 1))) := h1
    rw [show K.mul (K.add (K.mul t (s K t d (n + r + 1))) (K.neg (K.mul d (s K t d (n + r))))) (s K t d n)
        = K.add (K.mul t (K.mul (s K t d (n + r + 1)) (s K t d n))) (K.neg (K.mul d (K.mul (s K t d (n + r)) (s K t d n)))) by lib_ring,
      h1', h0]
    lib_ring

/-- **s_{n+r} s_n = s_{2n+r} + d^n s_r.** -/
theorem psum_mul (r : Nat) :
    K.mul (s K t d (n + r)) (s K t d n) = K.add (s K t d (n + n + r)) (K.mul (pw K d n) (s K t d r)) := (aux K t d n r).1

end LibPsumMul

#print axioms LibPsumMul.psum_mul

#print axioms LibPsumMul.aux

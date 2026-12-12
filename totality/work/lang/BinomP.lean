/-
  lang/BinomP — T49/T54 (step toward Teichmüller lifts modulo p^N): **the binomial expansion to second order** and its
  p-adic consequence, in any commutative ring K with P = (k + 1)·1:
    binom2       (a + y)^(n+1) = a^(n+1) + (n + 1)·a^n·y + y²·Q        (some Q)
    pow_lift     (a + P^(m+1)·b)^(k+1) = a^(k+1) + P^(m+2)·c           (some c)
  so raising to the p-th power improves congruences modulo powers of p by one: the basis of ψ(x) = lift(x)^(p^(N−1)) mod p^N.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Teich
import lib.RingTac

namespace BinomP

open FTAChain ZMod YMChain Frobenius

variable {A : Type} (K : DetChain.CRing A)

/-- **(a + y)^(n+1) = a^(n+1) + (n + 1) a^n y + y² Q**. -/
theorem binom2 (a y : A) : ∀ n : Nat, ∃ Q : A,
    pw K (K.add a y) (n + 1) = K.add (K.add (pw K a (n + 1)) (K.mul (nsm K (n + 1) K.one) (K.mul (pw K a n) y))) (K.mul (K.mul y y) Q)
  | 0 => ⟨K.zero, by
      show K.mul K.one (K.add a y) = K.add (K.add (K.mul K.one a) (K.mul (K.add K.zero K.one) (K.mul K.one y))) (K.mul (K.mul y y) K.zero)
      lib_ring⟩
  | n + 1 => by
    obtain ⟨Q, hQ⟩ := binom2 a y n
    refine ⟨K.add (K.mul (nsm K (n + 1) K.one) (pw K a n)) (K.mul Q (K.add a y)), ?_⟩
    show K.mul (pw K (K.add a y) (n + 1)) (K.add a y) =
      K.add (K.add (K.mul (pw K a (n + 1)) a) (K.mul (K.add (nsm K (n + 1) K.one) K.one) (K.mul (pw K a (n + 1)) y)))
        (K.mul (K.mul y y) (K.add (K.mul (nsm K (n + 1) K.one) (pw K a n)) (K.mul Q (K.add a y))))
    rw [hQ]
    show K.mul (K.add (K.add (K.mul (pw K a n) a) (K.mul (nsm K (n + 1) K.one) (K.mul (pw K a n) y))) (K.mul (K.mul y y) Q)) (K.add a y) =
      K.add (K.add (K.mul (K.mul (pw K a n) a) a) (K.mul (K.add (nsm K (n + 1) K.one) K.one) (K.mul (K.mul (pw K a n) a) y)))
        (K.mul (K.mul y y) (K.add (K.mul (nsm K (n + 1) K.one) (pw K a n)) (K.mul Q (K.add a y))))
    lib_ring

/-- **(a + P^(m+1) b)^p = a^p + P^(m+2) c**, P = p·1. -/
theorem pow_lift (k m : Nat) (a b : A) : ∃ c : A,
    pw K (K.add a (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b)) (k + 1) =
      K.add (pw K a (k + 1)) (K.mul (pw K (nsm K (k + 1) K.one) (m + 1 + 1)) c) := by
  obtain ⟨Q, hQ⟩ := binom2 K a (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b) k
  refine ⟨K.add (K.mul (pw K a k) b) (K.mul (K.mul (pw K (nsm K (k + 1) K.one) m) (K.mul b b)) Q), ?_⟩
  rw [hQ]
  show K.add (K.add (pw K a (k + 1)) (K.mul (nsm K (k + 1) K.one) (K.mul (pw K a k) (K.mul (K.mul (pw K (nsm K (k + 1) K.one) m) (nsm K (k + 1) K.one)) b))))
      (K.mul (K.mul (K.mul (K.mul (pw K (nsm K (k + 1) K.one) m) (nsm K (k + 1) K.one)) b) (K.mul (K.mul (pw K (nsm K (k + 1) K.one) m) (nsm K (k + 1) K.one)) b)) Q) =
    K.add (pw K a (k + 1)) (K.mul (K.mul (K.mul (pw K (nsm K (k + 1) K.one) m) (nsm K (k + 1) K.one)) (nsm K (k + 1) K.one))
      (K.add (K.mul (pw K a k) b) (K.mul (K.mul (pw K (nsm K (k + 1) K.one) m) (K.mul b b)) Q)))
  lib_ring

end BinomP

#print axioms BinomP.binom2
#print axioms BinomP.pow_lift

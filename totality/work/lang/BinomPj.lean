/-
  lang/BinomPj — T49/T54 (Teichmüller lifts modulo p^N, step 2): **raising to p^j gains j powers of p**:
    pow_lift_iter   (a + P^(m+1) b)^(p^j) = a^(p^j) + P^(m+1+j) c      (P = p·1, some c)
  With m = 0 and P^N = 0 (ℤ/p^N, j = N − 1) the lift x ↦ lift(x)^(p^(N−1)) is multiplicative modulo p^N.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.BinomP
import lang.TwoPower
import lib.Semi

namespace BinomP

open FTAChain ZMod YMChain Frobenius

variable {A : Type} (K : DetChain.CRing A)

/-- **(a + P^(m+1) b)^(p^j) = a^(p^j) + P^(m+1+j) c**. -/
theorem pow_lift_iter (k m : Nat) (a b : A) : ∀ j : Nat, ∃ c : A,
    pw K (K.add a (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b)) ((k + 1) ^ j) =
      K.add (pw K a ((k + 1) ^ j)) (K.mul (pw K (nsm K (k + 1) K.one) (m + 1 + j)) c)
  | 0 => ⟨b, by
      show pw K (K.add a (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b)) 1 =
        K.add (pw K a 1) (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b)
      show K.mul K.one (K.add a (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b)) =
        K.add (K.mul K.one a) (K.mul (pw K (nsm K (k + 1) K.one) (m + 1)) b)
      lib_ring⟩
  | j + 1 => by
    obtain ⟨c, hc⟩ := pow_lift_iter k m a b j
    obtain ⟨c', hc'⟩ := pow_lift K k (m + j) (pw K a ((k + 1) ^ j)) c
    refine ⟨c', ?_⟩
    rw [show (k + 1) ^ (j + 1) = (k + 1) ^ j * (k + 1) from rfl, ← TwoPower.pwpow, hc, ← TwoPower.pwpow,
      show m + 1 + j = m + j + 1 by lib_nat, hc', show m + j + 1 + 1 = m + 1 + (j + 1) by lib_nat]

end BinomP

#print axioms BinomP.pow_lift_iter

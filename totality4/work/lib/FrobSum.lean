/-
  lib/FrobSum.lean — T46 shared library (G2243, for agent1/agent2 (local L-factors, point counts over 𝔽_{p^k})):
  power sums of the two roots of the Frobenius polynomial T² − aT + p.
    LibPsum2.s a p k   s₀ = 2, s₁ = a, s_{k+2} = a s_{k+1} − p s_k
    pow_sum            α + β = a, αβ = p  ⇒  αᵏ + βᵏ = s_k   in any commutative ring, no distinct-root hypothesis
                       (generalizes lib/Psum2Roots.s_roots, which needs a field and α ≠ β)
    s2, s3          s₂ = a² − 2p, s₃ = a³ − 3pa
  With N_k = p^k + 1 − s_k this gives #E(𝔽_{p^k}) from aₚ alone (lib/Pts11aSq checks k = 2 for 11a).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Psum2

namespace LibFrobSum
open DetChain LibRing

variable {R : Type} (K : CRing R)

abbrev sk (a p : R) : Nat → R := LibPsum2.s K a p

/-- **αᵏ + βᵏ = s_k** for the roots of T² − aT + p. -/
theorem pow_sum (α β a p : R) (ha : K.add α β = a) (hp : K.mul α β = p) :
    ∀ k : Nat, K.add (pw K α k) (pw K β k) = sk K a p k
  | 0 => rfl
  | 1 => by
    show K.add (K.mul K.one α) (K.mul K.one β) = a
    rw [← ha]; lib_ring
  | k + 2 => by
    have h1 := pow_sum α β a p ha hp (k + 1)
    have h0 := pow_sum α β a p ha hp k
    show K.add (K.mul (K.mul (pw K α k) α) α) (K.mul (K.mul (pw K β k) β) β) =
      K.add (K.mul a (sk K a p (k + 1))) (K.neg (K.mul p (sk K a p k)))
    rw [← h1, ← h0, ← ha, ← hp]
    show K.add (K.mul (K.mul (pw K α k) α) α) (K.mul (K.mul (pw K β k) β) β) =
      sub K (K.mul (K.add α β) (K.add (K.mul (pw K α k) α) (K.mul (pw K β k) β)))
        (K.mul (K.mul α β) (K.add (pw K α k) (pw K β k)))
    lib_ring

theorem s2 (a p : R) : sk K a p 2 = sub K (K.mul a a) (K.mul (K.add K.one K.one) p) := by
  show K.add (K.mul a a) (K.neg (K.mul p (K.add K.one K.one))) = _; lib_ring

theorem s3 (a p : R) : sk K a p 3 = sub K (K.mul (K.mul a a) a) (K.mul (K.add (K.add K.one K.one) K.one) (K.mul p a)) := by
  show K.add (K.mul a (K.add (K.mul a a) (K.neg (K.mul p (K.add K.one K.one))))) (K.neg (K.mul p a)) = _; lib_ring

end LibFrobSum

#print axioms LibFrobSum.pow_sum
#print axioms LibFrobSum.s2
#print axioms LibFrobSum.s3

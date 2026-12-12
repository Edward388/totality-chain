/-
  lang/FrobIter — T43, cycle 185: x ↦ x^(p^N) is a ring map in every commutative ring of characteristic p.

    npow                 p^N on ℕ
    frob_iter_add        (a + b)^(p^N) = a^(p^N) + b^(p^N)       (Frobenius.frob_add, iterated)
    frob_iter_mul        (ab)^(p^N) = a^(p^N) b^(p^N)
    npow_int             ℤ-cast of p^N is ipow
  The input for the Frobenius of F[∛c] over any finite field F of order q = p^N (next: 𝔽_{q³} for every q ≡ 1 mod 3).

  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Frobenius
import lang.TwoPower
import lang.GaussFactor

namespace FrobIter

open FTAChain Frobenius

def npow (P : Nat) : Nat → Nat
  | 0 => 1
  | N + 1 => npow P N * P

variable {R : Type} (K : DetChain.CRing R)

theorem frob_iter_add (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1)
    (hp : nsm K (j + 1 + 1) K.one = K.zero) : ∀ N (a b : R),
    pw K (K.add a b) (npow (j + 1 + 1) N) = K.add (pw K a (npow (j + 1 + 1) N)) (pw K b (npow (j + 1 + 1) N))
  | 0, a, b => by
    show K.mul K.one (K.add a b) = K.add (K.mul K.one a) (K.mul K.one b)
    rw [K.one_mul, K.one_mul, K.one_mul]
  | N + 1, a, b => by
    show pw K (K.add a b) (npow (j + 1 + 1) N * (j + 1 + 1)) = K.add (pw K a (npow (j + 1 + 1) N * (j + 1 + 1))) (pw K b (npow (j + 1 + 1) N * (j + 1 + 1)))
    rw [← TwoPower.pwpow, ← TwoPower.pwpow, ← TwoPower.pwpow, frob_iter_add j hpr hp N a b, frob_add K j hpr hp]

theorem frob_iter_mul (n : Nat) (a b : R) : pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n) := pw_mul K a b n

theorem npow_int (P : Nat) : ∀ N, Int.ofNat (npow P N) = GaussFactor.ipow (Int.ofNat P) N
  | 0 => rfl
  | N + 1 => by
    show Int.ofNat (npow P N * P) = GaussFactor.ipow (Int.ofNat P) N * Int.ofNat P
    rw [← npow_int P N]; rfl

end FrobIter

#print axioms FrobIter.npow
#print axioms FrobIter.frob_iter_add
#print axioms FrobIter.frob_iter_mul
#print axioms FrobIter.npow_int

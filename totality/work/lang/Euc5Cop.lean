/-
  lang/Euc5Cop — T49 (ℓ = 5, per-prime data): **casts of distinct primes are nonzero**.
  For primes p ≠ q: q ≢ 0 (mod p) in Z/p, and q^e ≢ 0 (mod p) (no zero divisors), which are the hypotheses hQ and
  hp of lang/Euc5D1Spec.
    nsm_pow, cast_ne, cast_pow_ne
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ZMod
import lang.FinPow

namespace Euc5Cop

open FTAChain ZMod Frobenius

/-- n^e as a cast is the e-th power of the cast. -/
theorem nsm_pow {R : Type} (K : DetChain.CRing R) (x : Nat) : ∀ e, nsm K (x ^ e) K.one = pw K (nsm K x K.one) e
  | 0 => K.zero_add K.one
  | e + 1 => by
    show nsm K (x ^ e * x) K.one = K.mul (pw K (nsm K x K.one) e) (nsm K x K.one)
    rw [nsm_mul_nat, nsm_eq_mul, nsm_pow K x e, K.mul_comm]

/-- **a prime n' + 2 different from m + 2 is nonzero in Z/(m + 2).** -/
theorem cast_ne (m n' : Nat) (hn : ∀ d, Dv d (n' + 1 + 1) → d = 1 ∨ d = n' + 1 + 1) (hne : m + 1 + 1 ≠ n' + 1 + 1) :
    nsm (ring (m + 1)) (n' + 1 + 1) (ring (m + 1)).one ≠ (ring (m + 1)).zero := fun h => by
  have h2 : md (m + 1) (n' + 1 + 1) = 0 := (nsm_one_val (m + 1) (n' + 1 + 1)).symm.trans (congrArg Subtype.val h)
  match hn (m + 1 + 1) (md_zero_dv (m + 1) _ h2) with
  | Or.inl h1 => exact Nat.noConfusion (Nat.succ.inj h1)
  | Or.inr h1 => exact hne h1

/-- **q^e is nonzero in Z/p for primes p ≠ q.** -/
theorem cast_pow_ne (m n' : Nat) (hpr : ∀ d, Dv d (m + 1 + 1) → d = 1 ∨ d = m + 1 + 1)
    (hn : ∀ d, Dv d (n' + 1 + 1) → d = 1 ∨ d = n' + 1 + 1) (hne : m + 1 + 1 ≠ n' + 1 + 1) (e : Nat) :
    nsm (ring (m + 1)) ((n' + 1 + 1) ^ e) (ring (m + 1)).one ≠ (ring (m + 1)).zero := by
  rw [nsm_pow]
  exact FinPow.pw_ne_zero (ring (m + 1)) (nozd m hpr) _ (cast_ne m n' hn hne) e

end Euc5Cop

#print axioms Euc5Cop.nsm_pow
#print axioms Euc5Cop.cast_ne
#print axioms Euc5Cop.cast_pow_ne

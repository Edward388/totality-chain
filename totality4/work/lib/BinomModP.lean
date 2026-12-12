/-
  lib/BinomModP.lean — T46 shared library (G1866): binomial coefficients C(n, k) with n < p are nonzero in characteristic p.

    factN           n!
    C_fact          C(a + b, a)·a!·b! = (a + b)!
    fact_ne         n ≤ p − 1 ⇒ n! ≠ 0 in a domain of characteristic p
    binom_ne_p      k ≤ n ≤ p − 1 ⇒ C(n, k) ≠ 0 in a domain of characteristic p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CharNZ
import lib.Frob
import lib.Binom

namespace LibBinomModP
open DetChain LibRing LibBinom

def factN : Nat → Nat
  | 0 => 1
  | n + 1 => factN n * (n + 1)

theorem C_self : ∀ a, C a a = 1
  | 0 => rfl
  | a + 1 => by
    rw [pascal, C_self a]
    have h := C_gt a 0
    rw [Nat.add_zero] at h
    rw [h]

theorem C_fact_zero (a : Nat) : C (a + 0) a * factN a * factN 0 = factN (a + 0) := by
  rw [Nat.add_zero, C_self]; show 1 * factN a * 1 = factN a; lib_nat

theorem C_fact_step (b : Nat) (ih : ∀ a, C (a + b) a * factN a * factN b = factN (a + b)) :
    ∀ a, C (a + (b + 1)) a * factN a * factN (b + 1) = factN (a + (b + 1))
  | 0 => by
    rw [Nat.zero_add, C_zero_right]; show 1 * 1 * factN (b + 1) = _; lib_nat
  | a + 1 => by
    have i1 := C_fact_step b ih a
    have i2 := ih (a + 1)
    rw [show a + 1 + b = a + (b + 1) by lib_nat] at i2
    show C (a + 1 + b + 1) (a + 1) * (factN a * (a + 1)) * (factN b * (b + 1)) = factN (a + 1 + b) * (a + 1 + b + 1)
    rw [pascal, show a + 1 + b = a + (b + 1) by lib_nat]
    have e : (C (a + (b + 1)) a + C (a + (b + 1)) (a + 1)) * (factN a * (a + 1)) * (factN b * (b + 1))
        = (C (a + (b + 1)) a * factN a * (factN b * (b + 1))) * (a + 1)
          + (C (a + (b + 1)) (a + 1) * (factN a * (a + 1)) * factN b) * (b + 1) := by lib_nat
    rw [e]
    have i1' : C (a + (b + 1)) a * factN a * (factN b * (b + 1)) = factN (a + (b + 1)) := i1
    have i2' : C (a + (b + 1)) (a + 1) * (factN a * (a + 1)) * factN b = factN (a + (b + 1)) := i2
    rw [i1', i2']
    lib_nat

/-- **C(a + b, a)·a!·b! = (a + b)!** -/
theorem C_fact : ∀ b a, C (a + b) a * factN a * factN b = factN (a + b)
  | 0, a => C_fact_zero a
  | b + 1, a => C_fact_step b (C_fact b) a

variable {R : Type} (K : CRing R) (hK : NoZD K) (h10 : K.one ≠ K.zero) (p1 : Nat) (hp : LibZp.Prime1 p1)
  (hch : castN K (p1 + 1) = K.zero)

include hK h10 hp hch in
/-- **n! ≠ 0 for n ≤ p − 1.** -/
theorem fact_ne : ∀ n, n ≤ p1 → castN K (factN n) ≠ K.zero
  | 0, _ => fun h => h10 ((show K.one = K.add K.one K.zero by lib_ring).trans h)
  | n + 1, hn => fun h => by
    rw [show factN (n + 1) = factN n * (n + 1) from rfl, LibFrob.castN_mul K] at h
    cases hK _ _ h with
    | inl h1 => exact fact_ne n (Nat.le_trans (Nat.le_succ n) hn) h1
    | inr h1 => exact LibCharNZ.castN_ne K p1 hp hch h10 (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) hn h1

include hK h10 hp hch in
/-- **C(n, k) ≠ 0 in characteristic p for k ≤ n ≤ p − 1.** -/
theorem binom_ne_p (a b : Nat) (hn : a + b ≤ p1) : castN K (C (a + b) a) ≠ K.zero := fun h => by
  have e := congrArg (castN K) (C_fact b a)
  rw [LibFrob.castN_mul K, LibFrob.castN_mul K, h] at e
  exact fact_ne K hK h10 p1 hp hch (a + b) hn (e.symm.trans (by lib_ring))

end LibBinomModP

#print axioms LibBinomModP.C_self
#print axioms LibBinomModP.C_fact_zero
#print axioms LibBinomModP.C_fact_step
#print axioms LibBinomModP.C_fact
#print axioms LibBinomModP.fact_ne
#print axioms LibBinomModP.binom_ne_p

/-
  lib/ASigPowEq.lean — T46 shared library (divisor sums of prime powers that are prime powers):
    sig_engine       σ(p^e) = q^(k+K) with the AExpEngine tables for (a, b, c) = (p, q, p - 1)  ⇒  False
                     ((p - 1) σ(p^e) + 1 = p^(e+1), closed_nat)
    sig3_pow5        σ(3^a) = 5^k  ⇒  a = 0   (k ≥ 2 by the engine with M = 25, N = 11; k = 1: 3^(a+1) = 11)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AExpEngine
import lib.AOddPerfectList
import lib.AOddPerfect357

namespace LibASigPowEq
open DetChain LibInt LibMod LibAPowCycle LibAExpEngine LibAOddPerfectList

theorem sig_engine {P q K M N U V W : Nat} (hp : LibPrimePow.Prime (P + 1)) (hM : 1 < M) (hN : 1 < N)
    (hW : P * q ^ K = M * W)
    (h1 : (P + 1) ^ (U + 1) % M = 1)
    (t1 : allBelow (fun r => Nat.beq r 0 || !(Nat.beq ((P + 1) ^ r % M) 1)) U = true)
    (h2 : (P + 1) ^ (U + 1) % N = 1) (h3 : q ^ (V + 1) % N = 1)
    (t2 : allBelow (fun r => !(Nat.beq ((P * (q ^ r % N) + 1) % N) 1)) V = true) (e k : Nat)
    (hS : LibDivFun.sig intR 1 ((P + 1) ^ e) = ((q ^ (k + K) : Nat) : Int)) : False := by
  have hc := closed_nat hp e _ hS
  exact exp_engine hM hN hW h1 t1 h2 h3 t2 k (e + 1)
    (show (P + 1) ^ e * (P + 1) = _ by rw [Nat.mul_comm]; exact hc.symm)

theorem p3 : LibPrimePow.Prime 3 := LibPrimeB.prime_of_isPrimeB (by decide)

/-- **σ(3^a) is a power of 5 only for a = 0.** -/
theorem sig3_pow5 (a k : Nat) (hS : LibDivFun.sig intR 1 (3 ^ a) = ((5 ^ k : Nat) : Int)) : a = 0 := by
  have hc := closed_nat (P := 2) p3 a _ hS
  cases k with
  | zero =>
    cases a with
    | zero => rfl
    | succ a =>
      have e : (2 + 1) * (2 + 1) ^ (a + 1) = 9 * 3 ^ a + 0 := by
        show 3 * (3 ^ a * 3) = _; generalize 3 ^ a = X; lib_nat
      have h0 : 9 * 3 ^ a + 0 = 9 * 0 + 3 := e.symm.trans hc.symm
      exact (LibAOddPerfect357.mod_ne 9 (r := 0) (s := 3) (by decide) (by decide) (by decide) _ 0 h0).elim
  | succ k => cases k with
    | zero =>
      have h0 : 3 * 3 + 2 = 3 * 3 ^ a + 0 := hc
      exact (LibAOddPerfect357.mod_ne 3 (r := 2) (s := 0) (by decide) (by decide) (by decide) 3 (3 ^ a) h0).elim
    | succ k =>
      exact (sig_engine (q := 5) (K := 2) (M := 25) (N := 11) (U := 19) (V := 4) (W := 2) p3 (by decide) (by decide)
        rfl (by decide) (by decide) (by decide) (by decide) (by decide) a k hS).elim

end LibASigPowEq

#print axioms LibASigPowEq.sig_engine
#print axioms LibASigPowEq.sig3_pow5

#print axioms LibASigPowEq.p3

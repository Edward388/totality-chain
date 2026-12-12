/-
  lib/ATwoPrimes.lean — T46 shared library (for agent1/agent2 (divisor functions at p^a q^b)):
    cop_two_pows   p ≠ q primes:  gcd(p^a, q^b) = 1
    sigk_two       σ_k(p^a q^b) = geo(p^k, a) · geo(q^k, b)
    tau_two        τ(p^a q^b) = (a + 1)(b + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AAbundant
import lib.PhiFact

namespace LibATwoPrimes
open DetChain LibInt LibAFusionCount

theorem cop_two_pows {p q : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hpq : p ≠ q) (a b : Nat) :
    ∀ d, d ∣ p ^ a → d ∣ q ^ b → d = 1 :=
  LibPrimePow.cop_pow hp (fun h => hpq (LibPhiFact.prime_dvd_pow hp hq b h)) a

theorem sigk_two {p q : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hpq : p ≠ q) (k a b : Nat) :
    LibDivFun.sig intR k (p ^ a * q ^ b) = geo ((p ^ k : Nat) : Int) a * geo ((q ^ k : Nat) : Int) b := by
  have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  have hq0 : 0 < q := Nat.lt_trans Nat.zero_lt_one hq.1
  rw [LibASigmaHecke.sig_mul_cop k (LibMobiusPow.pw_pos hp0 a) (LibMobiusPow.pw_pos hq0 b) (cop_two_pows hp hq hpq a b),
    LibAFusionSigmaK.sigk_geo hp, LibAFusionSigmaK.sigk_geo hq]

theorem tau_two {p q : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hpq : p ≠ q) (a b : Nat) :
    LibARamGlobal.tau (p ^ a * q ^ b) = ((a + 1 : Nat) : Int) * ((b + 1 : Nat) : Int) := by
  show LibDivFun.sig intR 0 (p ^ a * q ^ b) = _
  rw [sigk_two hp hq hpq 0 a b]
  show geo 1 a * geo 1 b = _
  rw [LibATauHecke.geo_one a, LibATauHecke.geo_one b]

end LibATwoPrimes

#print axioms LibATwoPrimes.cop_two_pows
#print axioms LibATwoPrimes.sigk_two
#print axioms LibATwoPrimes.tau_two

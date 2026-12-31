/-
  lib/NTTPrimes.lean — T46 shared library, cycle 686 (G533, G534): NTT primes (Proth test) and compositeness of F₅.

    p998244353   119·2²³ + 1,  p167772161  5·2²⁵ + 1,  p469762049  7·2²⁶ + 1,  p754974721  45·2²⁴ + 1   are prime (a = 3, 3, 3, 11)
    f5_comp      641 ∣ 2³² + 1 (F₅ composite, Euler)
  Lean 4 core only, no axioms.
-/
import lib.ProthGen

set_option maxRecDepth 100000

namespace LibNTTPrimes
open LibProthGen

theorem p998244353 : ∀ d, d ∣ 998244353 → d = 1 ∨ d = 998244353 := proth_calc 22 119 998244352 3 rfl (by decide) rfl
theorem p167772161 : ∀ d, d ∣ 167772161 → d = 1 ∨ d = 167772161 := proth_calc 24 5 167772160 3 rfl (by decide) rfl
theorem p469762049 : ∀ d, d ∣ 469762049 → d = 1 ∨ d = 469762049 := proth_calc 25 7 469762048 3 rfl (by decide) rfl
theorem p754974721 : ∀ d, d ∣ 754974721 → d = 1 ∨ d = 754974721 := proth_calc 23 45 754974720 11 rfl (by decide) rfl

theorem f5_comp : 641 ∣ 2 ^ 32 + 1 ∧ 641 ≠ 1 ∧ 641 ≠ 2 ^ 32 + 1 := ⟨⟨6700417, rfl⟩, by decide, by decide⟩

end LibNTTPrimes

#print axioms LibNTTPrimes.p998244353
#print axioms LibNTTPrimes.p754974721
#print axioms LibNTTPrimes.f5_comp

#print axioms LibNTTPrimes.p167772161
#print axioms LibNTTPrimes.p469762049

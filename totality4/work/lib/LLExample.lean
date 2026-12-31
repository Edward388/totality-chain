/-
  lib/LLExample.lean — T46 shared library, cycle 676 (G515): computational bridge and examples for the Lucas–Lehmer test.

    llN M' k     s_k mod (M'+1) via core % (kernel GMP)
    ll_val       (s_k in ℤ/(M'+1)).val = llN M' k     (LibNatMod.mod_eq_md)
    ll_test      llN M' n = 0, M' + 2 = 2^{n+2} ⇒ the divisors of M' + 1 are 1 and itself
    m7, m13, m17, m19, m31   2⁷ − 1, 2¹³ − 1, 2¹⁷ − 1, 2¹⁹ − 1, 2³¹ − 1 are prime
  Lean 4 core only, no axioms.
-/
import lib.LLMain
import lib.NatModBridge

namespace LibLLExample
open DetChain LibRing LibMod LibLucasLehmer LibLucasEuler

def llN (M' : Nat) : Nat → Nat
  | 0 => ((1 % (M' + 1) + 1 % (M' + 1)) % (M' + 1) + (1 % (M' + 1) + 1 % (M' + 1)) % (M' + 1)) % (M' + 1)
  | k + 1 => ((llN M' k * llN M' k) % (M' + 1) + (M' * ((1 % (M' + 1) + 1 % (M' + 1)) % (M' + 1))) % (M' + 1)) % (M' + 1)

theorem ll_val (M' : Nat) : ∀ k, (ll (znR M') (four (znR M')) k).val = llN M' k
  | 0 => by
    show md (M' + 1) (md (M' + 1) (md (M' + 1) 1 + md (M' + 1) 1) + md (M' + 1) (md (M' + 1) 1 + md (M' + 1) 1)) = _
    simp only [← LibNatMod.mod_eq_md (pos M')]; rfl
  | k + 1 => by
    show md (M' + 1) (md (M' + 1) ((ll (znR M') (four (znR M')) k).val * (ll (znR M') (four (znR M')) k).val)
      + md (M' + 1) (M' * md (M' + 1) (md (M' + 1) 1 + md (M' + 1) 1))) = _
    rw [ll_val M' k]
    simp only [← LibNatMod.mod_eq_md (pos M')]; rfl

theorem ll_test (n M' : Nat) (hM : M' + 2 = 2 ^ (n + 2)) (h : llN M' n = 0) : ∀ d, d ∣ M' + 1 → d = 1 ∨ d = M' + 1 :=
  LibLLMain.ll_prime n M' hM (ext M' (by rw [ll_val, h]; rfl))

theorem m7 : ∀ d, d ∣ 127 → d = 1 ∨ d = 127 := ll_test 5 126 rfl rfl
theorem m13 : ∀ d, d ∣ 8191 → d = 1 ∨ d = 8191 := ll_test 11 8190 rfl rfl
theorem m17 : ∀ d, d ∣ 131071 → d = 1 ∨ d = 131071 := ll_test 15 131070 rfl rfl
theorem m19 : ∀ d, d ∣ 524287 → d = 1 ∨ d = 524287 := ll_test 17 524286 rfl rfl
theorem m31 : ∀ d, d ∣ 2147483647 → d = 1 ∨ d = 2147483647 := ll_test 29 2147483646 rfl rfl

end LibLLExample

#print axioms LibLLExample.ll_val
#print axioms LibLLExample.m7
#print axioms LibLLExample.m31

#print axioms LibLLExample.ll_test
#print axioms LibLLExample.m13
#print axioms LibLLExample.m17
#print axioms LibLLExample.m19

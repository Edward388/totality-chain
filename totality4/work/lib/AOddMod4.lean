/-
  lib/AOddMod4.lean — T46 shared library (an odd perfect number is 1 mod 4):
    one4_mul        (4a + 1)(4b + 1) = 4c + 1
    one4_pow        (4R + 1)^k = 4S + 1
    odd_sq_pow      (2c + 1)^(2j) = 4S + 1
    nval_one4       Euler shape (eulerP) and odd primes  ⇒  prod p_i^(a_i) = 4S + 1
    perfect_one4    σ(n) = 2n for n = prod p_i^(a_i) with distinct odd primes  ⇒  n ≡ 1 (mod 4)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddEuler
import lib.APowCycle

namespace LibAOddMod4
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibAPowCycle

def One4 (x : Nat) : Prop := ∃ S, x = 4 * S + 1

theorem one4_mul {x y : Nat} (hx : One4 x) (hy : One4 y) : One4 (x * y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨4 * a * b + a + b, by rw [ha, hb]; lib_nat⟩

theorem one4_pow {x : Nat} (hx : One4 x) : ∀ k, One4 (x ^ k)
  | 0 => ⟨0, rfl⟩
  | k + 1 => one4_mul (one4_pow hx k) hx

theorem odd_sq (c : Nat) : One4 ((2 * c + 1) ^ 2) := ⟨c * c + c, by
  show 1 * (2 * c + 1) * (2 * c + 1) = _; lib_nat⟩

theorem odd_sq_pow (c j : Nat) : One4 ((2 * c + 1) ^ (2 * j)) := by
  rw [show 2 * j = 2 * j by rfl, pow_mul_n]
  exact one4_pow (odd_sq c) j

theorem even_one4 {y : Nat × Nat} (ho : ∃ c, y.1 = 2 * c) (he : evenE y) : One4 ((y.1 + 1) ^ y.2) := by
  obtain ⟨c, hc⟩ := ho; obtain ⟨j, hj⟩ := he
  rw [hc, hj]; exact odd_sq_pow c j

theorem all_even_one4 : ∀ L : List (Nat × Nat), oddsP L → allL evenE L → One4 (nval L)
  | [], _, _ => ⟨0, rfl⟩
  | _ :: L, ho, he => one4_mul (even_one4 ho.1 he.1) (all_even_one4 L ho.2 he.2)

theorem nval_one4 : ∀ L : List (Nat × Nat), oddsP L → eulerP L → One4 (nval L)
  | [], _, h => h.elim
  | x :: L, ho, h => by
    cases h with
    | inl h =>
      obtain ⟨⟨R, hR⟩, _⟩ := h.1
      have hx : One4 ((x.1 + 1) ^ x.2) := by rw [hR]; exact one4_pow ⟨R, rfl⟩ x.2
      exact one4_mul hx (all_even_one4 L ho.2 h.2)
    | inr h => exact one4_mul (even_one4 ho.1 h.1) (nval_one4 L ho.2 h.2)

/-- **An odd perfect number is congruent to 1 modulo 4.** -/
theorem perfect_one4 (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L) (ho : oddsP L)
    (h : LibDivFun.sig intR 1 (nval L) = 2 * ((nval L : Nat) : Int)) : One4 (nval L) :=
  nval_one4 L ho (euler_form L hp hd ho h)

end LibAOddMod4

#print axioms LibAOddMod4.odd_sq_pow
#print axioms LibAOddMod4.nval_one4
#print axioms LibAOddMod4.perfect_one4

#print axioms LibAOddMod4.one4_mul
#print axioms LibAOddMod4.one4_pow
#print axioms LibAOddMod4.odd_sq
#print axioms LibAOddMod4.even_one4
#print axioms LibAOddMod4.all_even_one4

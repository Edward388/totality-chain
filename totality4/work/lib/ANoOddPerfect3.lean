/-
  lib/ANoOddPerfect3.lean — T46 shared library (no odd perfect number has exactly three prime factors):
    no_odd_perfect3   p < q < r odd primes:  σ(p^a q^b r^c) ≠ 2 p^a q^b r^c
      (AOddPerfect3Class: p = 3, q = 5, r ∈ {7, 11, 13}; then AOddPerfect357, AOddPerfect3511, AOddPerfect3513)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddPerfect3Class
import lib.AOddPerfect3513

namespace LibANoOddPerfect3
open DetChain LibInt

/-- **Sylvester: an odd perfect number has at least four distinct prime factors.** -/
theorem no_odd_perfect3 {p q r : Nat} (hp : LibPrimePow.Prime p) (hq : LibPrimePow.Prime q) (hr : LibPrimePow.Prime r)
    (hp2 : p ≠ 2) (hpq : p < q) (hqr : q < r) (a b c : Nat) :
    LibDivFun.sig intR 1 (p ^ a * (q ^ b * r ^ c)) ≠ 2 * ((p ^ a * (q ^ b * r ^ c) : Nat) : Int) := fun h => by
  obtain ⟨e3, e5, er⟩ := LibAOddPerfect3Class.three_class hp hq hr hp2 hpq hqr a b c h
  subst e3; subst e5
  cases er with
  | inl e7 => subst e7; exact LibAOddPerfect357.not_perfect_357 a b c h
  | inr er => cases er with
    | inl e11 => subst e11; exact LibAOddPerfect3511.not_perfect_3511 a b c h
    | inr e13 => subst e13; exact LibAOddPerfect3513.not_perfect_3513 a b c h

end LibANoOddPerfect3

#print axioms LibANoOddPerfect3.no_odd_perfect3

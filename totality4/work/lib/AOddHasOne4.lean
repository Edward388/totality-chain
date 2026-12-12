/-
  lib/AOddHasOne4.lean — T46 shared library (an odd perfect number has a prime factor ≡ 1 mod 4):
    no_special      every p_i ≡ 3 (mod 4)  ⇒  the Euler shape fails
    has_one4        σ(n) = 2n, n odd  ⇒  not every prime factor is 3 mod 4
    (so 3^a 7^b 11^c s^d with s ≡ 3 (mod 4), e.g. s = 19, 23, is never perfect)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOddEuler

namespace LibAOddHasOne4
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibAOddPerfect357

def all3 (L : List (Nat × Nat)) : Prop := allL (fun y => ∃ R, y.1 + 1 = 4 * R + 3) L

theorem no_special : ∀ L : List (Nat × Nat), all3 L → eulerP L → False
  | [], _, h => h
  | x :: L, h3, he => by
    cases he with
    | inl hs =>
      obtain ⟨R, hR⟩ := hs.1.1
      obtain ⟨R', hR'⟩ := h3.1
      exact mod_ne 4 (r := 3) (s := 1) (by decide) (by decide) (by decide) R' R (hR'.symm.trans hR)
    | inr hs => exact no_special L h3.2 hs.2

/-- **An odd perfect number has a prime factor congruent to 1 modulo 4.** -/
theorem has_one4 (L : List (Nat × Nat)) (hp : primesP L) (hd : distinctP L) (ho : oddsP L) (h3 : all3 L) :
    LibDivFun.sig intR 1 (nval L) ≠ 2 * ((nval L : Nat) : Int) := fun h =>
  no_special L h3 (euler_form L hp hd ho h)

end LibAOddHasOne4

#print axioms LibAOddHasOne4.no_special
#print axioms LibAOddHasOne4.has_one4

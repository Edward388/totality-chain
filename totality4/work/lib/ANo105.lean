/-
  lib/ANo105.lean — T46 shared library (Sylvester: no odd perfect number is divisible by 105):
    zeros_low, zeros_pm, zeros_sg    minimal exponents 0 on any list: lowP, prod p^0 = 1, prod sg(p, 0) = 1
    no105        n = 3^a 5^b 7^c · m with a, b, c ≥ 1 and m a product of further distinct odd primes  ⇒  n is not perfect
                 (Euler: the exponents of 3 and 7 (both 3 mod 4) are even, so ≥ 2; then σ(n)/n ≥ 13/9 · 6/5 · 57/49 > 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigLower

namespace LibANo105
open DetChain LibInt LibAOddPerfectList LibAOddEuler LibASigLower

def zeros : List (Nat × Nat) → List Nat
  | [] => []
  | _ :: L => 0 :: zeros L

theorem zeros_low : ∀ L : List (Nat × Nat), lowP L (zeros L)
  | [] => trivial
  | x :: L => ⟨Nat.zero_le x.2, zeros_low L⟩

theorem zeros_pm : ∀ L : List (Nat × Nat), pmL L (zeros L) = 1
  | [] => rfl
  | _ :: L => by show 1 * pmL L (zeros L) = 1; rw [zeros_pm L]

theorem zeros_sg : ∀ L : List (Nat × Nat), sgL L (zeros L) = 1
  | [] => rfl
  | _ :: L => by show 1 * sgL L (zeros L) = 1; rw [zeros_sg L]

/-- **Sylvester: an odd perfect number is not divisible by 105.** -/
theorem no105 (a b c : Nat) (L : List (Nat × Nat)) (hp : primesP ((2, a) :: (4, b) :: (6, c) :: L))
    (hd : distinctP ((2, a) :: (4, b) :: (6, c) :: L)) (ho : oddsP ((2, a) :: (4, b) :: (6, c) :: L))
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (h : LibDivFun.sig intR 1 (nval ((2, a) :: (4, b) :: (6, c) :: L))
      = 2 * ((nval ((2, a) :: (4, b) :: (6, c) :: L) : Nat) : Int)) : False := by
  have he := euler_form _ hp hd ho h
  obtain ⟨ea, he2⟩ := LibAOddPerfect371117.euler3 0 rfl he
  have hc2 : 2 ≤ c := by
    cases he2 with
    | inl hs5 => exact even_pos hs5.2.1 hc
    | inr hs5 => exact even_pos (LibAOddPerfect371117.euler3 1 rfl hs5.2).1 hc
  have hl : lowP ((2, a) :: (4, b) :: (6, c) :: L) (2 :: 1 :: 2 :: zeros L) :=
    ⟨even_pos ea ha, hb, hc2, zeros_low L⟩
  have hbound : 2 * pmL ((2, a) :: (4, b) :: (6, c) :: L) (2 :: 1 :: 2 :: zeros L)
      < sgL ((2, a) :: (4, b) :: (6, c) :: L) (2 :: 1 :: 2 :: zeros L) := by
    show 2 * (3 ^ 2 * (5 ^ 1 * (7 ^ 2 * pmL L (zeros L)))) < sg 3 2 * (sg 5 1 * (sg 7 2 * sgL L (zeros L)))
    rw [zeros_pm, zeros_sg]
    decide
  exact not_perfect_lower _ _ hp hd hl hbound h

end LibANo105

#print axioms LibANo105.zeros_pm
#print axioms LibANo105.no105

#print axioms LibANo105.zeros_low
#print axioms LibANo105.zeros_sg

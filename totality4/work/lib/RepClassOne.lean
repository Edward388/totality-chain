/-
  lib/RepClassOne.lean — T46 shared library (G2337, G2338, for agent1 T48 and agent2): consequences of lib/RedList.
    one_form      a table (chk) whose only reduced form is (1, 1, K) gives: n·c = t² + t + K ⇒ n = x² + xy + Ky²
    two_forms     the same with two listed forms
    rep7 … rep163 class number one, K = 2, 3, 5, 11, 17, 41 (d = 7, 11, 19, 43, 67, 163):
                  every n ≥ 1 dividing t² + t + K is represented by x² + xy + Ky²   (K = 41: Euler's t² + t + 41)
    rep31, rep59  class number three: n is represented by x² + xy + 8y² or 2x² + xy + 4y² (resp. x² + xy + 15y² or
                  3x² + xy + 5y²)
  Lean 4 core only, proofs by hand + decided tables, no axioms.
-/
import lib.RedList

namespace LibRepClassOne
open LibInt LibRepRed LibRedList

def L1 (K : Nat) (a β c : Nat) : Bool := decide (a = 1) && decide (β = 1) && decide (c = K)

theorem from_L1 {K a β c : Nat} {n : Int} (hL : L1 K a β c = true) (hR : Rep a (β : Int) c n) : Rep 1 1 K n := by
  obtain ⟨h12, h3⟩ := LibTwoSqPiQ.and_split hL
  obtain ⟨ha, hb⟩ := LibTwoSqPiQ.and_split h12
  have ea : a = 1 := of_decide_eq_true ha
  have eb : β = 1 := of_decide_eq_true hb
  have ec : c = K := of_decide_eq_true h3
  subst ea eb ec
  exact hR

/-- **One reduced form**: n·c = t² + t + K (K = k + 1) ⇒ n = x² + xy + Ky². -/
theorem one_form (k A : Nat) (hchk : chk (4 * k + 2) A (L1 (k + 1)) = true) (hA : 4 * k + 2 + 1 < 3 * (A + 1) * (A + 1))
    (a0 c : Nat) (t : Int) (h : ((a0 + 1 : Nat) : Int) * (c : Int) = t * t + t + ((k + 1 : Nat) : Int)) :
    Rep 1 1 (k + 1) ((a0 + 1 : Nat) : Int) := by
  obtain ⟨a, β, c', hL, hR⟩ := out_list hchk hA (split_gen a0 c k t h)
  exact from_L1 hL hR

def L2 (a1 c1 a2 c2 : Nat) (a β c : Nat) : Bool := L1 c1 a β c && decide (a1 = 1) || (decide (a = a2) && decide (β = 1) && decide (c = c2))

theorem two_forms (k A a2 c2 : Nat) (hchk : chk (4 * k + 2) A (L2 1 (k + 1) a2 c2) = true)
    (hA : 4 * k + 2 + 1 < 3 * (A + 1) * (A + 1))
    (a0 c : Nat) (t : Int) (h : ((a0 + 1 : Nat) : Int) * (c : Int) = t * t + t + ((k + 1 : Nat) : Int)) :
    Rep 1 1 (k + 1) ((a0 + 1 : Nat) : Int) ∨ Rep a2 1 c2 ((a0 + 1 : Nat) : Int) := by
  obtain ⟨a, β, c', hL, hR⟩ := out_list hchk hA (split_gen a0 c k t h)
  unfold L2 at hL
  cases h1 : (L1 (k + 1) a β c' && decide (1 = 1)) with
  | true =>
    obtain ⟨hl, _⟩ := LibTwoSqPiQ.and_split h1
    exact Or.inl (from_L1 hl hR)
  | false =>
    rw [h1] at hL
    have h2 : (decide (a = a2) && decide (β = 1) && decide (c' = c2)) = true := hL
    obtain ⟨h12, h3⟩ := LibTwoSqPiQ.and_split h2
    obtain ⟨ha, hb⟩ := LibTwoSqPiQ.and_split h12
    have ea : a = a2 := of_decide_eq_true ha
    have eb : β = 1 := of_decide_eq_true hb
    have ec : c' = c2 := of_decide_eq_true h3
    subst ea eb ec
    exact Or.inr hR

def One (k : Nat) : Prop := ∀ (a0 c : Nat) (t : Int),
  ((a0 + 1 : Nat) : Int) * (c : Int) = t * t + t + ((k + 1 : Nat) : Int) → Rep 1 1 (k + 1) ((a0 + 1 : Nat) : Int)

def Two (k a2 c2 : Nat) : Prop := ∀ (a0 c : Nat) (t : Int),
  ((a0 + 1 : Nat) : Int) * (c : Int) = t * t + t + ((k + 1 : Nat) : Int) →
    Rep 1 1 (k + 1) ((a0 + 1 : Nat) : Int) ∨ Rep a2 1 c2 ((a0 + 1 : Nat) : Int)

theorem rep7 : One 1 := one_form 1 1 (by decide) (by decide)
theorem rep11 : One 2 := one_form 2 1 (by decide) (by decide)
theorem rep19 : One 4 := one_form 4 2 (by decide) (by decide)
theorem rep43 : One 10 := one_form 10 3 (by decide +kernel) (by decide)
theorem rep67 : One 16 := one_form 16 4 (by decide +kernel) (by decide)

/-- **Euler**: every n ≥ 1 dividing t² + t + 41 is x² + xy + 41y². -/
theorem rep163 : One 40 := one_form 40 7 (by decide +kernel) (by decide)

theorem rep31 : Two 7 2 4 := two_forms 7 3 2 4 (by decide +kernel) (by decide)
theorem rep59 : Two 14 3 5 := two_forms 14 4 3 5 (by decide +kernel) (by decide)

end LibRepClassOne

#print axioms LibRepClassOne.one_form
#print axioms LibRepClassOne.two_forms
#print axioms LibRepClassOne.rep7
#print axioms LibRepClassOne.rep11
#print axioms LibRepClassOne.rep19
#print axioms LibRepClassOne.rep43
#print axioms LibRepClassOne.rep67
#print axioms LibRepClassOne.rep163
#print axioms LibRepClassOne.rep31
#print axioms LibRepClassOne.rep59

#print axioms LibRepClassOne.from_L1

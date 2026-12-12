/-
  hodge/CurveSplit20.lean — T41 cycle 946 (goal G585 / G544b): six of the nine Open20 orbits are curve × curve.
  A fourfold character c = β ⊔ γ with |β| = |γ| = 3 and Σβ ≡ Σγ ≡ 0 (mod m) comes, by Shioda's inductive
  structure (cited, not formalized here), from H¹(C) ⊗ H¹(C) on a product of two Fermat curves of degree m.
  There it is a class of type (1,1) exactly when, for every unit t, the two fractional sums are {m, 2m}:
    tsum t β = m ∧ tsum t γ = 2m   or   tsum t β = 2m ∧ tsum t γ = m,
  and then it is algebraic by the Lefschetz (1,1) theorem (cited). The checks below are rfl:
    m = 20: [1, 1, 18] ⊔ [6, 17, 17]
    m = 21: [1, 4, 16] ⊔ [9, 15, 18],  [1, 4, 16] ⊔ [10, 13, 19]
    m = 24: [1, 1, 22] ⊔ [10, 19, 19], [1, 1, 22] ⊔ [14, 17, 17], [1, 6, 17] ⊔ [4, 22, 22]
  The m = 24 orbits [1, 1, 13, 18, 19, 20], [1, 1, 14, 17, 19, 20], [1, 8, 9, 13, 20, 21] have no zero-sum triple;
  they split as S ⊔ T with a connecting value b ≡ −ΣS, and (S, b), (T, m − b) balanced surface characters — the
  surface × surface case of the inductive structure (Hodge classes on Fermat surfaces, Lefschetz (1,1); cited):
    [1, 13, 18 | 16] ⊔ [1, 19, 20 | 8],  [1, 14, 17 | 16] ⊔ [1, 19, 20 | 8],  [1, 8, 20 | 19] ⊔ [9, 13, 21 | 5].
  So every Open20 orbit is reached by the inductive structure from curves and surfaces.

  Lean 4 core plus hodge/Indecomp (tsum), hodge/FermatPrime (units), rfl.
-/
import hodge.Indecomp

namespace CurveSplit20
open Indecomp

def lsum : List Nat → Nat
  | [] => 0
  | a :: l => a + lsum l

/-- curve × curve test: both triples sum to 0 mod m and every unit gives fractional sums {m, 2m} -/
def ccTest (m : Nat) (b g : List Nat) : Bool :=
  Nat.beq b.length 3 && Nat.beq g.length 3 && Nat.beq (lsum b % m) 0 && Nat.beq (lsum g % m) 0 &&
  (FermatPrime.units m).all (fun t =>
    (Nat.beq (tsum m t b) m && Nat.beq (tsum m t g) (2 * m)) ||
    (Nat.beq (tsum m t b) (2 * m) && Nat.beq (tsum m t g) m))

/-- the orbit representative is the concatenation, up to order -/
def splitOK (m : Nat) (c b g : List Nat) : Bool := ccTest m b g && List.isPerm (b ++ g) c

/-- surface × surface test with connecting value b: (S, b) and (T, m − b) balanced, b ≡ −ΣS, b ≠ 0 -/
def ssOK (m : Nat) (c S T : List Nat) (b : Nat) : Bool :=
  Nat.beq S.length 3 && Nat.beq T.length 3 && Nat.beq ((lsum S + b) % m) 0 && !(Nat.beq b 0) && Nat.blt b m &&
  bal m (S ++ [b]) && bal m (T ++ [m - b]) && List.isPerm (S ++ T) c

theorem cc20_0 : splitOK 20 [1, 1, 6, 17, 17, 18] [1, 1, 18] [6, 17, 17] = true := rfl
theorem cc21_1 : splitOK 21 [1, 4, 9, 15, 16, 18] [1, 4, 16] [9, 15, 18] = true := rfl
theorem cc21_2 : splitOK 21 [1, 4, 10, 13, 16, 19] [1, 4, 16] [10, 13, 19] = true := rfl
theorem cc24_3 : splitOK 24 [1, 1, 10, 19, 19, 22] [1, 1, 22] [10, 19, 19] = true := rfl
theorem cc24_5 : splitOK 24 [1, 1, 14, 17, 17, 22] [1, 1, 22] [14, 17, 17] = true := rfl
theorem cc24_7 : splitOK 24 [1, 4, 6, 17, 22, 22] [1, 6, 17] [4, 22, 22] = true := rfl

theorem ss24_4 : ssOK 24 [1, 1, 13, 18, 19, 20] [1, 13, 18] [1, 19, 20] 16 = true := rfl
theorem ss24_6 : ssOK 24 [1, 1, 14, 17, 19, 20] [1, 14, 17] [1, 19, 20] 16 = true := rfl
theorem ss24_8 : ssOK 24 [1, 8, 9, 13, 20, 21] [1, 8, 20] [9, 13, 21] 19 = true := rfl

end CurveSplit20

#print axioms CurveSplit20.cc20_0
#print axioms CurveSplit20.cc21_1
#print axioms CurveSplit20.cc21_2
#print axioms CurveSplit20.cc24_3
#print axioms CurveSplit20.cc24_5
#print axioms CurveSplit20.cc24_7
#print axioms CurveSplit20.ss24_4
#print axioms CurveSplit20.ss24_6
#print axioms CurveSplit20.ss24_8

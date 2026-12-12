/-
  hodge/SeedGlue.lean — T41 cycle 983 (goals G498b, G510b): two of the four open length-5 seeds split along a
  connecting value b (b ≡ −ΣS mod m) into a balanced triple of the Triple family and a balanced quadruple
  (a Hodge character of a Fermat surface, algebraic by Lefschetz (1,1), cited):
    m = 70: [1, 9, 44, 53, 68] = [1, 53, 68 | 18] ⊔ [9, 44 | 52],   [9, 44, 52] = Triple(9)
    m = 48: [1, 16, 25, 38, 40] = [1, 25, 38 | 32] ⊔ [16, 40 | 16],  [16, 16, 40] = Triple(16)
  The other two seeds (m = 70: [1, 29, 43, 45, 57]; m = 72: [2, 10, 50, 54, 64]) have only the trivial splits
  (a singleton with its complement), computed over all 2⁵ subsets.

  Lean 4 core plus hodge/CurveSplit20 (lsum), hodge/Indecomp (bal), rfl.
-/
import hodge.CurveSplit20

namespace SeedGlue
open Indecomp CurveSplit20

/-- S ⊔ T = c (up to order), b ≡ −ΣS, (S, b) and (T, m − b) balanced -/
def glueOK (m : Nat) (c S T : List Nat) (b : Nat) : Bool :=
  Nat.beq ((lsum S + b) % m) 0 && !(Nat.beq b 0) && Nat.blt b m &&
  bal m (S ++ [b]) && bal m (T ++ [m - b]) && List.isPerm (S ++ T) c

theorem seed70 : glueOK 70 [1, 9, 44, 53, 68] [1, 53, 68] [9, 44] 18 = true := rfl
theorem seed48 : glueOK 48 [1, 16, 25, 38, 40] [1, 25, 38] [16, 40] 32 = true := rfl

end SeedGlue

#print axioms SeedGlue.seed70
#print axioms SeedGlue.seed48

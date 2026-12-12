/-
  hodge/Glue.lean — T41 cycle 774 (goal G485): gluing balanced characters along a complementary pair (the
  character form of Shioda's inductive structure, for lists of any length):
    X ⊔ [z] balanced, Y ⊔ [m − z] balanced, 0 < z < m  ⇒  X ⊔ Y balanced.
  Computation (Open148 data): 3 of the 6 unreached orbits at m = 140 and 32 of the 50 at m = 144 are
  [a, a + m/2] ⊔ R with R ⊔ [2a] balanced, i.e. Triple(a) glued to a length-5 character along {2a, m − 2a}.

  Lean 4 core plus hodge/QFamHalf (bal_congr), hodge/PairBal (pair_bal), hodge/BalAppend, lib/Semi.
    glue         the statement
-/
import hodge.QFamHalf

namespace Glue
open Indecomp HalfGeneral BalAppend PairBal QFamHalf GcdHand

theorem glue (m' z : Nat) (X Y : List Nat) (hz0 : 0 < z) (hzm : z < m' + 1)
    (hX : bal (m' + 1) (X ++ [z]) = true) (hY : bal (m' + 1) (Y ++ [m' + 1 - z]) = true) :
    bal (m' + 1) (X ++ Y) = true := by
  have hs : z + (m' + 1 - z) = m' + 1 := by rw [Nat.add_comm]; exact sub_add' _ _ (Nat.le_of_lt hzm)
  have hw0 : 0 < m' + 1 - z := by
    cases hc : m' + 1 - z with
    | zero => rw [hc, Nat.add_zero] at hs; rw [hs] at hzm; exact absurd hzm (Nat.lt_irrefl _)
    | succ c => exact Nat.succ_pos c
  have P := pair_bal m' z (m' + 1 - z) hs hz0 hw0
  have XY := bal_append _ _ _ hX hY
  apply bal_cancel _ [z, m' + 1 - z] _ P
  apply bal_congr _ _ _ _ _ XY
  · intro t
    rw [tsum_app, tsum_app, tsum_app, tsum_app, tsum_app]
    show tsum (m' + 1) t X + ((t * z) % (m' + 1) + 0) + (tsum (m' + 1) t Y + ((t * (m' + 1 - z)) % (m' + 1) + 0))
      = (t * z) % (m' + 1) + ((t * (m' + 1 - z)) % (m' + 1) + 0) + (tsum (m' + 1) t X + tsum (m' + 1) t Y)
    lib_nat
  · rw [len_app, len_app, len_app, len_app, len_app]
    show X.length + 1 + (Y.length + 1) = 2 + (X.length + Y.length)
    lib_nat

end Glue

#print axioms Glue.glue

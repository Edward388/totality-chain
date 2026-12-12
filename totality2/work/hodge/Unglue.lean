/-
  hodge/Unglue.lean — T41 cycle 804 (goal G516): the converse of Glue. If X ⊔ Y and X ⊔ [z] are balanced
  (0 < z < m), then Y ⊔ [m − z] is balanced. So, given one glued piece, gluing is an equivalence:
    X ⊔ Y balanced  ⇔  Y ⊔ [m − z] balanced        (when X ⊔ [z] is balanced).

  Lean 4 core plus hodge/Glue (glue), hodge/QFamHalf (bal_congr), hodge/PairBal (pair_bal), hodge/BalAppend.
    unglue      the converse
    glue_iff    the equivalence
-/
import hodge.Glue

namespace Unglue
open Indecomp HalfGeneral BalAppend PairBal QFamHalf GcdHand Glue

theorem unglue (m' z : Nat) (X Y : List Nat) (hz0 : 0 < z) (hzm : z < m' + 1)
    (hX : bal (m' + 1) (X ++ [z]) = true) (hXY : bal (m' + 1) (X ++ Y) = true) :
    bal (m' + 1) (Y ++ [m' + 1 - z]) = true := by
  have hs : z + (m' + 1 - z) = m' + 1 := by rw [Nat.add_comm]; exact sub_add' _ _ (Nat.le_of_lt hzm)
  have hw0 : 0 < m' + 1 - z := by
    cases hc : m' + 1 - z with
    | zero => rw [hc, Nat.add_zero] at hs; rw [hs] at hzm; exact absurd hzm (Nat.lt_irrefl _)
    | succ c => exact Nat.succ_pos c
  have P := pair_bal m' z (m' + 1 - z) hs hz0 hw0
  have big := bal_append _ _ _ hXY P
  apply bal_cancel _ (X ++ [z]) _ hX
  apply bal_congr _ _ _ _ _ big
  · intro t
    rw [tsum_app, tsum_app, tsum_app, tsum_app, tsum_app]
    show tsum (m' + 1) t X + tsum (m' + 1) t Y + ((t * z) % (m' + 1) + ((t * (m' + 1 - z)) % (m' + 1) + 0))
      = tsum (m' + 1) t X + ((t * z) % (m' + 1) + 0) + (tsum (m' + 1) t Y + ((t * (m' + 1 - z)) % (m' + 1) + 0))
    lib_nat
  · rw [len_app, len_app, len_app, len_app, len_app]
    show X.length + Y.length + 2 = X.length + 1 + (Y.length + 1)
    lib_nat

theorem glue_iff (m' z : Nat) (X Y : List Nat) (hz0 : 0 < z) (hzm : z < m' + 1)
    (hX : bal (m' + 1) (X ++ [z]) = true) :
    bal (m' + 1) (X ++ Y) = true ↔ bal (m' + 1) (Y ++ [m' + 1 - z]) = true :=
  ⟨unglue m' z X Y hz0 hzm hX, glue m' z X Y hz0 hzm hX⟩

end Unglue

#print axioms Unglue.unglue
#print axioms Unglue.glue_iff

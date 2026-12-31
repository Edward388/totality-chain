/-
  T330 piece 3539. found/Pnp3539 -- chain 3, step c5d-14a: the head-layer positivity HdOk for the bound list.
  Call a bound list positive (Pos2) when both entries of every pair are at least 1. tlB keeps it positive, and the
  bound field of the j-th dnS state is a positive list with j fewer entries (dnS_pos2), so for j below the length its
  head is an actual entry and both of its coordinates are at least 1 (hdOk_of). Window 4's bound list bdOf E Gl is
  positive when every layer has n >= 1 (pos2_bdOf: Eb >= 1 by le_Eb3, BP >= 1 by one_le_BP), so HdOk holds for it
  with J = |Gl| (hdOk_bdOf).
    * Pos2, pos2_tl, dnS_pos2, hdOk_of, NPos, pos2_bdOf, len_bdOf, hdOk_bdOf.
  CIC dependence: none.
-/
import found.Pnp3518
import lib.acc.AccMajFinal
import lib.acc.AccLayerNormP
namespace Found.Pnp3539
set_option autoImplicit false
open Found.Pnp3514 (dnS)
open Found.Pnp3518 (HdOk)

def Pos2 : List (Nat × Nat) -> Prop
  | [] => True
  | b :: B => (1 <= b.1 /\ 1 <= b.2) /\ Pos2 B

theorem pos2_tl : forall B : List (Nat × Nat), Pos2 B -> Pos2 (LibAccDepthBd.tlB B)
  | [], _ => trivial
  | _ :: _, h => h.2

theorem dnS_pos2 (B : List (Nat × Nat)) (D N : Nat) (hB : Pos2 B) : forall j, j <= B.length ->
    Pos2 (dnS B D N j).1 /\ (dnS B D N j).1.length + j = B.length
  | 0, _ => ⟨hB, rfl⟩
  | j + 1, hj => by
    obtain ⟨ih1, ih2⟩ := dnS_pos2 B D N hB j (Nat.le_of_succ_le hj)
    show Pos2 (LibAccDepthBd.tlB (dnS B D N j).1) /\ (LibAccDepthBd.tlB (dnS B D N j).1).length + (j + 1) = B.length
    revert ih1 ih2
    cases (dnS B D N j).1 with
    | nil =>
      intro _ ih2
      have h0 : j = B.length := (Nat.zero_add j).symm.trans ih2
      exact absurd (Nat.le_trans hj (Nat.le_of_eq h0.symm)) (Nat.not_succ_le_self j)
    | cons b t =>
      intro ih1 ih2
      exact ⟨ih1.2, (Nat.succ_add t.length j).symm.trans ih2⟩

/-- **HdOk from positivity of the bound list.** -/
theorem hdOk_of (B : List (Nat × Nat)) (D N : Nat) (hB : Pos2 B) : HdOk B D N B.length := by
  intro j hj
  obtain ⟨p, l⟩ := dnS_pos2 B D N hB j (Nat.le_of_lt hj)
  revert p l
  cases (dnS B D N j).1 with
  | nil =>
    intro _ l
    have h0 : j = B.length := (Nat.zero_add j).symm.trans l
    exact absurd (Nat.lt_of_lt_of_le hj (Nat.le_of_eq h0.symm)) (Nat.lt_irrefl j)
  | cons b t =>
    intro p _
    exact p.1

/-- every layer has n >= 1. -/
def NPos : LibAccTopMajC.GL -> Prop
  | [] => True
  | (_, _, n, _) :: Gl => 1 <= n /\ NPos Gl

theorem pos2_bdOf (E : Nat) : forall Gl : LibAccTopMajC.GL, NPos Gl -> Pos2 (LibAccMajFinal.bdOf E Gl)
  | [], _ => trivial
  | (_, k, n, t) :: Gl, ⟨hn, h⟩ =>
    ⟨⟨LibAccLayerDeg.le_Eb3 k t E, LibAccLayerNormP.one_le_BP n k t E hn⟩, pos2_bdOf E Gl h⟩

theorem len_bdOf (E : Nat) : forall Gl : LibAccTopMajC.GL, (LibAccMajFinal.bdOf E Gl).length = Gl.length
  | [] => rfl
  | (_, _, _, _) :: Gl => congrArg Nat.succ (len_bdOf E Gl)

/-- **HdOk for window 4's bound list, with J the number of layers.** -/
theorem hdOk_bdOf (E D N : Nat) (Gl : LibAccTopMajC.GL) (h : NPos Gl) :
    HdOk (LibAccMajFinal.bdOf E Gl) D N Gl.length := by
  have e := len_bdOf E Gl
  rw [← e]
  exact hdOk_of _ D N (pos2_bdOf E Gl h)

end Found.Pnp3539

#print axioms Found.Pnp3539.pos2_tl
#print axioms Found.Pnp3539.dnS_pos2
#print axioms Found.Pnp3539.hdOk_of
#print axioms Found.Pnp3539.pos2_bdOf
#print axioms Found.Pnp3539.len_bdOf
#print axioms Found.Pnp3539.hdOk_bdOf

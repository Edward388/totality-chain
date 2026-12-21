/-
  T330 piece 2165. found/Pnp2165 -- the instruction list of the supplies (route (a)-2, concrete checker H10
  step (v), part (E6) F6d). SetupL lists the supplies of the front test (Pnp2155): six constant pushes
  (PushesL, Pnp1925), the count field read (FldAtSL, Pnp1926), the clearing of the position register
  (ClrAtL) and the unary turn (BUAtL, Pnp1922), each starting where the one before ends (sO is the start
  of the field read). setup_of_code: a program holding SetupL at o has the supplies layout SetupAt at o.

  sO, SetupL, setup_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2164
import found.Pnp2163
import found.Pnp1922
import found.Pnp1926

namespace Found.Pnp2165

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1925 (PushesL PushesAt_of_code)
open Found.Pnp1929 (code_app code_eq PushesL_len)
open Found.Pnp2151 (aB)
open Found.Pnp2155 (SetupAt)

/-- The start of the field read in the supplies list. -/
def sO (o W s N : Nat) (pj : List Bool) : Nat :=
  o + (onesL W).length + (onesL W).length + (onesL s).length + (onesL (N + 3)).length + (aB (N + 1)).length +
    (aB (binV pj)).length

def SetupL (o k W s N : Nat) (pj : List Bool) : List IIns :=
  PushesL 1 (onesL W) ++ (PushesL 2 (onesL W) ++ (PushesL 3 (onesL s) ++ (PushesL 4 (onesL (N + 3)) ++
    (PushesL 5 (aB (N + 1)) ++ (PushesL 6 (aB (binV pj)) ++ (Found.Pnp1926.FldAtSL (sO o W s N pj) k 1 10 8 ++
    (Found.Pnp1922.ClrAtL (sO o W s N pj + 25) 13 (sO o W s N pj + 26) ++
    Found.Pnp1922.BUAtL (sO o W s N pj + 26) 8 9 7 35 (sO o W s N pj + 26 + 19))))))))

theorem setup_of_code (q : List IIns) (o k W s N : Nat) (pj : List Bool) (h : CodeAt q o (SetupL o k W s N pj)) :
    SetupAt q o (o + (onesL W).length) (o + (onesL W).length + (onesL W).length)
      (o + (onesL W).length + (onesL W).length + (onesL s).length)
      (o + (onesL W).length + (onesL W).length + (onesL s).length + (onesL (N + 3)).length)
      (o + (onesL W).length + (onesL W).length + (onesL s).length + (onesL (N + 3)).length + (aB (N + 1)).length)
      (sO o W s N pj) (sO o W s N pj + 26) (sO o W s N pj + 26 + 19) k W s N pj := by
  obtain ⟨c1, r1⟩ := code_app q _ _ _ h
  rw [PushesL_len] at r1
  obtain ⟨c2, r2⟩ := code_app q _ _ _ r1
  rw [PushesL_len] at r2
  obtain ⟨c3, r3⟩ := code_app q _ _ _ r2
  rw [PushesL_len] at r3
  obtain ⟨c4, r4⟩ := code_app q _ _ _ r3
  rw [PushesL_len] at r4
  obtain ⟨c5, r5⟩ := code_app q _ _ _ r4
  rw [PushesL_len] at r5
  obtain ⟨c6, r6⟩ := code_app q _ _ _ r5
  rw [PushesL_len] at r6
  obtain ⟨c7, r7⟩ := code_app q _ _ _ r6
  obtain ⟨c8, c9⟩ := code_app q _ _ _ r7
  exact ⟨PushesAt_of_code q 1 _ _ c1, rfl, PushesAt_of_code q 2 _ _ c2, rfl, PushesAt_of_code q 3 _ _ c3, rfl,
    PushesAt_of_code q 4 _ _ c4, rfl, PushesAt_of_code q 5 _ _ c5, rfl, PushesAt_of_code q 6 _ _ c6, rfl,
    Found.Pnp1926.FldAtS_of_code q _ k 1 10 8 c7, Found.Pnp1922.ClrAt_of_code q _ 13 _ c8,
    Found.Pnp1922.BUAt_of_code q _ 8 9 7 35 _ c9⟩

end Found.Pnp2165

#print axioms Found.Pnp2165.sO
#print axioms Found.Pnp2165.SetupL
#print axioms Found.Pnp2165.setup_of_code

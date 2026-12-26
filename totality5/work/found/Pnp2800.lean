/-
  T330 piece 2800. found/Pnp2800 -- W53s attack (d), step d-1: the mod 6 top splits into a mod 2 and a mod 3 top.
  A number is 0 mod 6 exactly when it is 0 mod 2 and 0 mod 3 (md6_zero). So a depth-2 circuit with MOD_6 top {0}
  over period-6 gates (Top6, Pnp2612) computes AND as the AND of a MOD_2-top and a MOD_3-top circuit over the same
  gates (top6_split): AND x = [c + cnt x = 0 mod 2] && [c + cnt x = 0 mod 3]. Each half is 1 on the all-ones input
  and every zero input of AND falsifies at least one half; attack (d) bounds each half separately.
    * md6_zero, top6_split.
  CIC dependence: none.
-/
import found.Pnp2799
namespace Found.Pnp2800
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)

theorem md6_zero (v : Nat) : Nat.beq (md 6 v) 0 = (Nat.beq (md 2 v) 0 && Nat.beq (md 3 v) 0) := by
  rw [<- Found.Pnp2698.md2_of6 v, <- Found.Pnp2698.md3_of6 v]
  have h := LibMod.md_lt (Found.Pnp2678.six_pos) v
  generalize md 6 v = r at h
  obtain e|e|e|e|e|e := Found.Pnp2659.lt6 r h <;> (subst e; rfl)

/-- **AND as a mod 2 top and a mod 3 top over the same gates.** -/
theorem top6_split (n c : Nat) (gs : List Gate) (h : Found.Pnp2612.Top6 n c gs) (x : Nat -> Bool) :
    LibAccDagAnd.andB x n = (Nat.beq (md 2 (c + cnt n x gs)) 0 && Nat.beq (md 3 (c + cnt n x gs)) 0) := by
  rw [<- h.2 x, md6_zero]

end Found.Pnp2800

#print axioms Found.Pnp2800.md6_zero
#print axioms Found.Pnp2800.top6_split

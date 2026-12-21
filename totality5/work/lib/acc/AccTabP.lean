/-
  lib/acc/AccTabP.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: bridge to Pnp824's truth table.
  asgP is a copy of Found.Pnp191.asg and tabP m f := (allBitsP m).map (fun y => evA (asgP y) f) is Found.Pnp824.tabA
  written with these copies. asgP y i = asgB y i (asgP_asgB), so tabP m f = tabA m f (tabP_tabA): easy_tab_szc
  gives a witness y0 = tabP m g, the form of Pnp824's EasyAcc.
    asgP, tabP, asgP_asgB, map_mapL, mapL_congr, tabP_tabA
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTabShape

namespace LibAccTabP
open Found.Pnp815 LibAccEwAF2 LibAccEwDegOps LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccLBridge LibAccRestrict

def asgP : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: x, i + 1 => asgP x i

def tabP (m : Nat) (f : AF) : List Bool := (allBitsP m).map (fun y => evA (asgP y) f)

theorem asgP_asgB : ∀ (y : List Bool) (i : Nat), asgP y i = asgB y i
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: x, i + 1 => asgP_asgB x i

theorem map_mapL {A B : Type} (g : A → B) : ∀ l : List A, l.map g = mapL g l
  | [] => rfl
  | a :: l => congrArg (g a :: ·) (map_mapL g l)

theorem mapL_congr {A B : Type} (g g' : A → B) (h : ∀ a, g a = g' a) : ∀ l : List A, mapL g l = mapL g' l
  | [] => rfl
  | a :: l => by
    show g a :: mapL g l = g' a :: mapL g' l
    rw [h a, mapL_congr g g' h l]

/-- **Pnp824's truth table is tabA.** -/
theorem tabP_tabA (m : Nat) (f : AF) : tabP m f = tabA m f := by
  unfold tabP
  rw [map_mapL, allBitsP_cube]
  exact mapL_congr _ _ (fun y => ev_congr _ _ (fun i => asgP_asgB y i) f) (cube m)

end LibAccTabP

#print axioms LibAccTabP.asgP_asgB
#print axioms LibAccTabP.map_mapL
#print axioms LibAccTabP.mapL_congr
#print axioms LibAccTabP.tabP_tabA

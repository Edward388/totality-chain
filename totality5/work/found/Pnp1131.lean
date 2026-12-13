/-
  T330 piece 1131. found/Pnp1131 -- a level equal to its co-level collapses the hierarchy onto it
  (route (a)-3: if every language at level j + 1 is at co-level j + 1, then by Pnp1102 collapse_up
  every higher level is inside level j + 1, and by Pnp1123 the level, the co-level and the middle
  class at j + 1 coincide; the case j = 0 is "NP_RM inside coNP_RM collapses the hierarchy to NP_RM").

  level_collapse, level_delta, np_conp_collapse.
    * level_collapse, level_delta, np_conp_collapse.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1128
import found.Pnp1102

namespace Found.Pnp1131

open Found.Pnp914 (SigK)
open Found.Pnp1117 (PiK DeltaK)

theorem level_collapse (j : Nat) (h : forall L, SigK (j + 1) L -> PiK (j + 1) L) :
    forall (k : Nat) (L : List Bool -> Bool), SigK (j + 1 + k) L -> SigK (j + 1) L :=
  Found.Pnp1102.collapse_up j h

theorem level_delta (j : Nat) (h : forall L, SigK (j + 1) L -> PiK (j + 1) L) :
    forall (k : Nat) (L : List Bool -> Bool), SigK (j + 1 + k) L -> DeltaK (j + 1) L := fun k L hL =>
  have hs := level_collapse j h k L hL
  ⟨hs, h L hs⟩

theorem np_conp_collapse (h : forall L, SigK 1 L -> PiK 1 L) :
    forall (k : Nat) (L : List Bool -> Bool), SigK (0 + 1 + k) L -> SigK 1 L :=
  level_collapse 0 h

end Found.Pnp1131

#print axioms Found.Pnp1131.level_collapse
#print axioms Found.Pnp1131.level_delta
#print axioms Found.Pnp1131.np_conp_collapse

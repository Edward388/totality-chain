/-
  T330 piece 1312. found/Pnp1312 -- DLINL is inside DLINS (route (a)-2, step (viii), PNP_MAP note 91
  progress 43: every program names finitely many registers, so some T > 16 bounds them all
  (progT_exists; regOf is the register an instruction names, and T grows by regOf + 1 per
  instruction), and Pnp1311.dlin_short then turns every DLINL language into a DLINS language
  (dlinL_dlins): linear time on the indexed machine is linear time on the short-read machine).

  regOf; nok_lt, nok_mono, progT_exists, dlinL_dlins.
    * progT_exists, dlinL_dlins.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1311

namespace Found.Pnp1312

open Found.Pnp774 (IIns inthI)
open Found.Pnp1110 (DLINL)
open Found.Pnp1310 (NOk)
open Found.Pnp1311 (ProgT DLINS dlin_short)

/-- The register an instruction names (0 for a jump). -/
def regOf : IIns -> Nat
  | .base (.push r _) => r
  | .base (.pop r _ _ _) => r
  | .base (.jmp _) => 0
  | .rdx _ i _ _ _ => i

theorem nok_lt (T : Nat) : forall ins : IIns, regOf ins < T -> NOk T ins
  | .base (.push _ _), h => h
  | .base (.pop _ _ _ _), h => h
  | .base (.jmp _), _ => True.intro
  | .rdx _ _ _ _ _, h => h

theorem nok_mono (T T' : Nat) (h : T <= T') : forall ins : IIns, NOk T ins -> NOk T' ins
  | .base (.push _ _), q => Nat.lt_of_lt_of_le q h
  | .base (.pop _ _ _ _), q => Nat.lt_of_lt_of_le q h
  | .base (.jmp _), _ => True.intro
  | .rdx _ _ _ _ _, q => Nat.lt_of_lt_of_le q h

/-- Some T > 16 bounds every register a program names. -/
theorem progT_exists : forall p : List IIns, Exists fun T => 16 < T /\ ProgT T p
  | [] => ⟨17, Nat.lt_succ_self 16, fun _ _ h => nomatch h⟩
  | ins :: p => match progT_exists p with
    | ⟨T, hT, hp⟩ =>
      ⟨T + (regOf ins + 1), Nat.lt_of_lt_of_le hT (Nat.le_add_right T _), fun n i h => by
        cases n with
        | zero =>
          cases h
          exact nok_lt _ ins (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ T))
        | succ n => exact nok_mono T _ (Nat.le_add_right T _) i (hp n i h)⟩

/-- Linear time on the indexed machine is linear time on the short-read machine. -/
theorem dlinL_dlins (L : List (List Bool) -> Bool) (h : DLINL L) : DLINS L :=
  match h with
  | ⟨p, a, c, s, hp⟩ => match progT_exists p with
    | ⟨T, hT, hok⟩ => dlin_short L p a c s T hT hok hp

end Found.Pnp1312

#print axioms Found.Pnp1312.nok_lt
#print axioms Found.Pnp1312.nok_mono
#print axioms Found.Pnp1312.progT_exists
#print axioms Found.Pnp1312.dlinL_dlins

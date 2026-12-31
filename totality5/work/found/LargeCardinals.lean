/-
  T188. found/LargeCardinals — large cardinals as a point, in the form
  available from the coordinates: the meta-language's universe hierarchy
  gives a tower of universes in Aczel's V (generalizing T104 to every level).
  * liftU : V_u → V_{u+1}, respecting ≈.
  * U_u := {liftU a | a ∈ V_u} ∈ V_{u+1}; every lifted set lies in U_u.
  * Tower: the lift of U_u lies in U_{u+1} (an inaccessible-like hierarchy:
    "every set lies in a universe", TG, at every level).
  Specific large-cardinal axioms (measurable, Woodin, …) are further
  conditions (cited).

  Lean 4 core only, hand-written proofs, no axioms.
  CIC dependence: universe hierarchy.
-/
import found.Mostowski

namespace Found

namespace LC

open WF

universe u

def liftU : V.{u} → V.{u + 1}
  | .sup I f => .sup (ULift.{u + 1} I) (fun i => liftU (f i.down))

theorem liftU_eq : (x y : V.{u}) → Eq' x y → Eq' (liftU x) (liftU y)
  | .sup _ _, .sup _ _, ⟨e1, e2⟩ =>
    ⟨fun i => match e1 i.down with | ⟨j, e⟩ => ⟨⟨j⟩, liftU_eq _ _ e⟩,
     fun j => match e2 j.down with | ⟨i, e⟩ => ⟨⟨i⟩, liftU_eq _ _ e⟩⟩

def U : V.{u + 1} := .sup V.{u} liftU

theorem in_U (a : V.{u}) : Mem (liftU a) U.{u} := ⟨a, eq_refl _⟩

/-- the tower: U_u (lifted) is a member of U_{u+1} -/
theorem tower : Mem (liftU U.{u}) U.{u + 1} := in_U U.{u}

theorem U_resp {a b : V.{u}} (h : Eq' a b) : Eq' (liftU a) (liftU b) := liftU_eq a b h

end LC

end Found

#print axioms Found.LC.liftU_eq
#print axioms Found.LC.in_U
#print axioms Found.LC.tower
#print axioms Found.LC.U_resp

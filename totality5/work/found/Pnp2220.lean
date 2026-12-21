/-
  T330 piece 2220. found/Pnp2220 -- the yes side of the clause checker when the proof carries the
  assignment only on the variables that occur (gap reduction, window 5 side; the proof table is finite,
  so it can agree with the assignment only on a bounded set of variables).

  OnC e s pi c: at every variable of the clause c, nthB pi (e v) = s v; OnF: the same for every clause of F.
  Under OnC the renamed clause is satisfied by pi exactly when s satisfies it (sat_encOn). The i-th clause
  of F (or the tautology on d past the end) satisfies OnC when OnF holds and the tautology variable d is
  carried (on_nth). So the clause checker accepts every random string when cnfv s (F z) and OnF hold
  (cnf_yesOn).
    * OnC, OnF, sat_encOn, on_taut, on_nth, cnf_yesOn.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2219

namespace Found.Pnp2220

set_option autoImplicit false

open Found.Pnp8 (pol clv cnfv)
open Found.Pnp2217 (nthB)
open Found.Pnp2218 (litOk satC clQ)
open Found.Pnp2219 (lit_pol encC taut nthCl clv_nth)

/-- pi carries s at every variable of the clause. -/
def OnC {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) : List (Bool × α) -> Prop
  | [] => True
  | l :: c => nthB pi (e l.2) = s l.2 /\ OnC e s pi c

/-- pi carries s at every variable of every clause. -/
def OnF {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) : List (List (Bool × α)) -> Prop
  | [] => True
  | c :: F => OnC e s pi c /\ OnF e s pi F

theorem sat_encOn {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) :
    forall c : List (Bool × α), OnC e s pi c -> satC (encC e c) pi = clv s c
  | [], _ => rfl
  | l :: c, h => by
    show (litOk l.1 (nthB pi (e l.2)) || satC (encC e c) pi) = (pol l.1 (s l.2) || clv s c)
    rw [h.1, lit_pol, sat_encOn e s pi c h.2]

theorem on_taut {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) (d : α) (hd : nthB pi (e d) = s d) :
    OnC e s pi (taut d) :=
  And.intro hd (And.intro hd True.intro)

theorem on_nth {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) (d : α) (hd : nthB pi (e d) = s d) :
    forall (F : List (List (Bool × α))) (i : Nat), OnF e s pi F -> OnC e s pi (nthCl d F i)
  | [], _, _ => on_taut e s pi d hd
  | _ :: _, 0, h => h.1
  | _ :: F, i + 1, h => on_nth e s pi d hd F i h.2

/-- A CNF satisfied by s, carried by pi on its variables: the clause checker accepts every random string. -/
theorem cnf_yesOn {α : Type} (e : α -> Nat) (d : α) (F : List Bool -> List (List (Bool × α)))
    (ix : List Bool -> Nat) (z pi : List Bool) (s : α -> Bool) (hd : nthB pi (e d) = s d)
    (hon : OnF e s pi (F z)) (hF : cnfv s (F z) = true) :
    forall r : List Bool, clQ (fun z r => encC e (nthCl d (F z) (ix r))) z r pi = true := fun r => by
  show satC (encC e (nthCl d (F z) (ix r))) pi = true
  rw [sat_encOn e s pi _ (on_nth e s pi d hd (F z) (ix r) hon)]
  exact clv_nth s d (F z) (ix r) hF

end Found.Pnp2220

#print axioms Found.Pnp2220.OnC
#print axioms Found.Pnp2220.OnF
#print axioms Found.Pnp2220.sat_encOn
#print axioms Found.Pnp2220.on_taut
#print axioms Found.Pnp2220.on_nth
#print axioms Found.Pnp2220.cnf_yesOn

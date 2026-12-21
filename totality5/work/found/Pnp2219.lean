/-
  T330 piece 2219. found/Pnp2219 -- any CNF satisfied by an assignment gives the yes side of the
  clause checker, through an encoding of the variables as proof positions (gap reduction, window 5
  side: the machine tableau CNF of Pnp9 plugs in here).

  encC e c renames the variables of the clause c to positions e v. If the proof pi carries the
  assignment s at these positions (nthB pi (e v) = s v), the renamed clause is satisfied by pi exactly
  when s satisfies the clause (lit_pol, sat_enc). nthCl F i is the i-th clause of F, and a tautology past
  the end, so every index names a clause that s satisfies when cnfv s F (clv_nth). So the clause checker
  that reads the index ix r from the random string accepts every random string (cnf_yes).
    * lit_pol, encC, sat_enc, taut, nthCl, clv_nth, cnf_yes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2218
import found.Pnp9

namespace Found.Pnp2219

set_option autoImplicit false

open Found.Pnp8 (pol litv clv cnfv)
open Found.Pnp2217 (nthB)
open Found.Pnp2218 (litOk satC clQ)

theorem lit_pol : forall b v : Bool, litOk b v = pol b v
  | true, true => rfl
  | true, false => rfl
  | false, true => rfl
  | false, false => rfl

/-- Rename the variables of a clause to proof positions. -/
def encC {α : Type} (e : α -> Nat) : List (Bool × α) -> List (Bool × Nat)
  | [] => []
  | l :: c => (l.1, e l.2) :: encC e c

theorem sat_enc {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) (hp : forall v, nthB pi (e v) = s v) :
    forall c : List (Bool × α), satC (encC e c) pi = clv s c
  | [] => rfl
  | l :: c => by
    show (litOk l.1 (nthB pi (e l.2)) || satC (encC e c) pi) = (pol l.1 (s l.2) || clv s c)
    rw [hp l.2, lit_pol, sat_enc e s pi hp c]

/-- A tautology on the variable d. -/
def taut {α : Type} (d : α) : List (Bool × α) := [(true, d), (false, d)]

/-- The i-th clause, a tautology past the end. -/
def nthCl {α : Type} (d : α) : List (List (Bool × α)) -> Nat -> List (Bool × α)
  | [], _ => taut d
  | c :: _, 0 => c
  | _ :: F, i + 1 => nthCl d F i

theorem or_l (a b : Bool) (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem and_l' (a b : Bool) (h : (a && b) = true) : a = true :=
  match a, b, h with
  | true, _, _ => rfl

theorem and_r' (a b : Bool) (h : (a && b) = true) : b = true :=
  match a, b, h with
  | true, true, _ => rfl

theorem taut_ok {α : Type} (s : α -> Bool) (d : α) : clv s (taut d) = true :=
  match h : s d with
  | true => by
      show (pol true (s d) || (pol false (s d) || false)) = true
      rw [h]
      rfl
  | false => by
      show (pol true (s d) || (pol false (s d) || false)) = true
      rw [h]
      rfl

theorem clv_nth {α : Type} (s : α -> Bool) (d : α) :
    forall (F : List (List (Bool × α))) (i : Nat), cnfv s F = true -> clv s (nthCl d F i) = true
  | [], _, _ => taut_ok s d
  | _ :: _, 0, h => and_l' _ _ h
  | _ :: F, i + 1, h => clv_nth s d F i (and_r' _ _ h)

/-- A CNF satisfied by s, carried by pi at the positions e: the clause checker accepts every random string. -/
theorem cnf_yes {α : Type} (e : α -> Nat) (d : α) (F : List Bool -> List (List (Bool × α))) (ix : List Bool -> Nat)
    (z pi : List Bool) (s : α -> Bool) (hp : forall v, nthB pi (e v) = s v) (hF : cnfv s (F z) = true) :
    forall r : List Bool, clQ (fun z r => encC e (nthCl d (F z) (ix r))) z r pi = true := fun r => by
  show satC (encC e (nthCl d (F z) (ix r))) pi = true
  rw [sat_enc e s pi hp]
  exact clv_nth s d (F z) (ix r) hF

end Found.Pnp2219

#print axioms Found.Pnp2219.lit_pol
#print axioms Found.Pnp2219.encC
#print axioms Found.Pnp2219.sat_enc
#print axioms Found.Pnp2219.taut
#print axioms Found.Pnp2219.nthCl
#print axioms Found.Pnp2219.or_l
#print axioms Found.Pnp2219.and_l'
#print axioms Found.Pnp2219.and_r'
#print axioms Found.Pnp2219.taut_ok
#print axioms Found.Pnp2219.clv_nth
#print axioms Found.Pnp2219.cnf_yes

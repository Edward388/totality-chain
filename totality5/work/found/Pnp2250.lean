/-
  T330 piece 2250. found/Pnp2250 -- the Cook-Levin CNF of a machine as step windows plus a list of unit
  clauses (gap reduction, window 5 side: joins the tableau gap theorem Pnp2249 to Pnp11 and Pnp14).

  toCl U is the CNF of the unit clauses of U; it holds exactly when UnitsOK (cnf_toCl). The boundary
  clauses, the acceptance clause and the pin clauses of the tableau CNF full (Pnp11) are toCl of the explicit
  unit list fullU = boundU ++ ((true, (T, (0, 0))) :: pinU ps) (bounds_toCl, pins_toCl), so the CNF holds
  exactly when the step condition holds and every unit clause of fullU holds (full_iff). fullU is nonempty
  (fullU_pos).
    * toCl, cnf_toCl, toCl_app, units_app, boundU, toCl_forR, bounds_toCl, pinU, pins_toCl, fullU, fullU_pos,
      full_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2249
import found.Pnp14

namespace Found.Pnp2250

set_option autoImplicit false

open Found.Pnp8 (pol clv cnfv)
open Found.Pnp9 (V forR windows bounds tab Steps cnfv_append windows_iff and_tt)
open Found.Pnp11 (accCl pinCl full unit_clause)
open Found.Pnp2243 (band_l band_r)
open Found.Pnp2248 (UnitsOK)

/-- The CNF of a list of unit clauses. -/
def toCl : List (Bool × V) -> List (List (Bool × V))
  | [] => []
  | l :: us => [l] :: toCl us

theorem cnf_toCl (s : V -> Bool) : forall us : List (Bool × V), (cnfv s (toCl us) = true -> UnitsOK s us) /\
    (UnitsOK s us -> cnfv s (toCl us) = true)
  | [] => And.intro (fun _ => True.intro) (fun _ => rfl)
  | l :: us => And.intro
      (fun h => by
        have h' : (clv s [l] && cnfv s (toCl us)) = true := h
        have e := (unit_clause s l.1 l.2).1 (band_l h')
        refine And.intro ?_ ((cnf_toCl s us).1 (band_r h'))
        rw [e]
        exact Found.Pnp8.pol_self l.1)
      (fun h => by
        show (clv s [l] && cnfv s (toCl us)) = true
        rw [(unit_clause s l.1 l.2).2 (Found.Pnp8.pol_eq _ _ h.1), (cnf_toCl s us).2 h.2]
        rfl)

theorem toCl_app (B : List (Bool × V)) : forall A : List (Bool × V), toCl (A ++ B) = toCl A ++ toCl B
  | [] => rfl
  | l :: A => congrArg (List.cons [l]) (toCl_app B A)

theorem units_app (s : V -> Bool) (B : List (Bool × V)) : forall A : List (Bool × V),
    (UnitsOK s (A ++ B) -> UnitsOK s A /\ UnitsOK s B) /\ (UnitsOK s A -> UnitsOK s B -> UnitsOK s (A ++ B))
  | [] => And.intro (fun h => And.intro True.intro h) (fun _ h => h)
  | _ :: A => And.intro
      (fun h => And.intro (And.intro h.1 ((units_app s B A).1 h.2).1) ((units_app s B A).1 h.2).2)
      (fun ha hb => And.intro ha.1 ((units_app s B A).2 ha.2 hb))

/-- The boundary units. -/
def boundU (k W T : Nat) : List (Bool × V) := forR (T + 1) (fun t => forR k (fun b => [(false, (t, (W, b)))]))

theorem toCl_forR (g : Nat -> List (Bool × V)) : forall n, toCl (forR n g) = forR n (fun i => toCl (g i))
  | 0 => rfl
  | n + 1 => by
    show toCl (forR n g ++ g n) = forR n (fun i => toCl (g i)) ++ toCl (g n)
    rw [toCl_app, toCl_forR g n]

theorem bounds_toCl (k W T : Nat) : bounds k W T = toCl (boundU k W T) := by
  show forR (T + 1) (fun t => forR k (fun b => [[(false, (t, (W, b)))]])) = toCl (forR (T + 1) (fun t => forR k (fun b => [(false, (t, (W, b)))])))
  rw [toCl_forR]
  exact congrArg (forR (T + 1)) rfl |>.trans (by
    show forR (T + 1) (fun t => forR k (fun b => [[(false, (t, (W, b)))]])) =
      forR (T + 1) (fun t => toCl (forR k (fun b => [(false, (t, (W, b)))])))
    exact forR_congr (T + 1) (fun t => (toCl_forR (fun b => [(false, (t, (W, b)))]) k).symm))
  where
    forR_congr {β : Type} : forall (n : Nat) {f g : Nat -> List β}, (forall i, f i = g i) -> forR n f = forR n g
      | 0, _, _, _ => rfl
      | n + 1, _, _, h => by show forR n _ ++ _ = forR n _ ++ _; rw [forR_congr n h, h n]

/-- The pin units. -/
def pinU : List (Nat × (Nat × Bool)) -> List (Bool × V)
  | [] => []
  | (j, (b, v)) :: ps => (v, (0, (j, b))) :: pinU ps

theorem pins_toCl : forall ps : List (Nat × (Nat × Bool)), pinCl ps = toCl (pinU ps)
  | [] => rfl
  | (j, (b, v)) :: ps => congrArg (List.cons [(v, (0, (j, b)))]) (pins_toCl ps)

/-- All unit clauses of the tableau CNF. -/
def fullU (k W T : Nat) (ps : List (Nat × (Nat × Bool))) : List (Bool × V) :=
  boundU k W T ++ ((true, (T, (0, 0))) :: pinU ps)

theorem fullU_pos (k W T : Nat) (ps : List (Nat × (Nat × Bool))) : 0 < (fullU k W T ps).length := by
  show 0 < (boundU k W T ++ ((true, (T, (0, 0))) :: pinU ps)).length
  rw [Found.Pnp9.length_app]
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left _ _)

theorem full_iff (s : V -> Bool) (delta : List Bool -> Nat -> Bool) (k W T : Nat) (ps : List (Nat × (Nat × Bool))) :
    (cnfv s (full delta k W T ps) = true -> Steps s delta k W T /\ UnitsOK s (fullU k W T ps)) /\
    (Steps s delta k W T -> UnitsOK s (fullU k W T ps) -> cnfv s (full delta k W T ps) = true) := by
  have e : full delta k W T ps = windows delta k W T ++ toCl (fullU k W T ps) := by
    show (windows delta k W T ++ bounds k W T) ++ (accCl T :: pinCl ps) = _
    rw [bounds_toCl, pins_toCl]
    show (windows delta k W T ++ toCl (boundU k W T)) ++ toCl ((true, (T, (0, 0))) :: pinU ps) =
      windows delta k W T ++ toCl (boundU k W T ++ ((true, (T, (0, 0))) :: pinU ps))
    rw [toCl_app, app_assoc]
  rw [e, cnfv_append]
  apply And.intro
  · intro h
    exact And.intro ((windows_iff s delta k W T).1 (band_l h)) ((cnf_toCl s _).1 (band_r h))
  · intro hs hu
    exact and_tt ((windows_iff s delta k W T).2 hs) ((cnf_toCl s _).2 hu)
  where
    app_assoc {β : Type} (B C : List β) : forall A : List β, (A ++ B) ++ C = A ++ (B ++ C)
      | [] => rfl
      | a :: A => congrArg (List.cons a) (app_assoc B C A)

end Found.Pnp2250

#print axioms Found.Pnp2250.toCl
#print axioms Found.Pnp2250.cnf_toCl
#print axioms Found.Pnp2250.toCl_app
#print axioms Found.Pnp2250.units_app
#print axioms Found.Pnp2250.boundU
#print axioms Found.Pnp2250.toCl_forR
#print axioms Found.Pnp2250.bounds_toCl
#print axioms Found.Pnp2250.pinU
#print axioms Found.Pnp2250.pins_toCl
#print axioms Found.Pnp2250.fullU
#print axioms Found.Pnp2250.fullU_pos
#print axioms Found.Pnp2250.full_iff

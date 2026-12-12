/-
  T330 piece 287. found/Pnp287 -- the Cook--Levin tableau with acceptance at any of several cells
  (route W, step W4c (2)).

  Pnp11 accepts when bit 0 of cell 0 is set at time T. A machine that keeps its answer in a
  state bit carries it on the head cell, and after halting the head may sit on one of a few
  cells. Here the acceptance clause is the disjunction of the positive literals of a list js of
  (cell, bit) places at time T: the CNF fullA is satisfiable iff some start configuration with a
  false boundary cell and the pins makes one of those places true at time T.
    * posCl, AnyTrue, AllIn, fullA;
    * posCl_to, posCl_of, any_congr, cook_levin_any.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp11

namespace Found.Pnp287

open Found.Pnp8
open Found.Pnp9
open Found.Pnp10
open Found.Pnp11 (pinCl PinsOK pins_iff)

/-- The clause: one of the places js is true at time T. -/
def posCl (T : Nat) : List (Nat × Nat) -> List (Bool × V)
  | [] => []
  | (j, b) :: js => (true, (T, (j, b))) :: posCl T js

def AnyTrue (c : Conf) : List (Nat × Nat) -> Prop
  | [] => False
  | (j, b) :: js => c j b = true \/ AnyTrue c js

def AllIn (W k : Nat) : List (Nat × Nat) -> Prop
  | [] => True
  | (j, b) :: js => j < W + 1 /\ b < k /\ AllIn W k js

def fullA (delta : List Bool -> Nat -> Bool) (k W T : Nat) (js : List (Nat × Nat))
    (ps : List (Nat × (Nat × Bool))) : List (List (Bool × V)) :=
  tab delta k W T ++ (posCl T js :: pinCl ps)

theorem posCl_to (s : V -> Bool) (T : Nat) : forall js : List (Nat × Nat),
    clv s (posCl T js) = true -> AnyTrue (sl s T) js
  | [], h => Bool.noConfusion h
  | (j, b) :: js, h => by
    cases hx : s (T, (j, b)) with
    | true => exact Or.inl hx
    | false =>
      have h' : (s (T, (j, b)) || clv s (posCl T js)) = true := h
      rw [hx] at h'
      exact Or.inr (posCl_to s T js h')

theorem posCl_of (s : V -> Bool) (T : Nat) : forall js : List (Nat × Nat),
    AnyTrue (sl s T) js -> clv s (posCl T js) = true
  | [], h => nomatch h
  | (j, b) :: js, h => by
    show (s (T, (j, b)) || clv s (posCl T js)) = true
    cases h with
    | inl h1 =>
      have h1' : s (T, (j, b)) = true := h1
      rw [h1']
      rfl
    | inr h2 =>
      rw [posCl_of s T js h2]
      cases s (T, (j, b)) <;> rfl

theorem any_congr (W k : Nat) (x y : Conf) (hxy : forall j, j < W + 1 -> forall b, b < k -> x j b = y j b) :
    forall js : List (Nat × Nat), AllIn W k js -> AnyTrue x js -> AnyTrue y js
  | [], _, h => nomatch h
  | (j, b) :: js, ha, h => by
    cases h with
    | inl h1 => exact Or.inl ((hxy j ha.1 b ha.2.1).symm.trans h1)
    | inr h2 => exact Or.inr (any_congr W k x y hxy js ha.2.2 h2)

/-- Cook--Levin with acceptance at any of the places js at time T. -/
theorem cook_levin_any (delta : List Bool -> Nat -> Bool) (k W T : Nat) (_hk : 0 < k)
    (js : List (Nat × Nat)) (hjs : AllIn W k js) (ps : List (Nat × (Nat × Bool))) :
    ((Exists fun s : V -> Bool => cnfv s (fullA delta k W T js ps) = true) ->
      Exists fun c0 : Conf => (forall b, b < k -> c0 W b = false) /\ PinsOK c0 ps /\
        AnyTrue (runW delta k W T c0) js) /\
    ((Exists fun c0 : Conf => (forall b, b < k -> c0 W b = false) /\ PinsOK c0 ps /\
        AnyTrue (runW delta k W T c0) js) ->
      Exists fun s : V -> Bool => cnfv s (fullA delta k W T js ps) = true) := by
  apply And.intro
  · intro h
    exact Exists.elim h fun s hs => by
      have h1 : (cnfv s (tab delta k W T) && (clv s (posCl T js) && cnfv s (pinCl ps))) = true :=
        (cnfv_append s _ _).symm.trans hs
      have htab := (tab_iff s delta k W T).1 (and_l h1)
      have hacc := posCl_to s T js (and_l (and_r h1))
      have hpin := (pins_iff s ps).1 (and_r (and_r h1))
      exact Exists.intro (sl s 0) (And.intro (fun b hb => htab.2 0 (Nat.zero_lt_succ T) b hb)
        (And.intro hpin (any_congr W k (sl s T) _
          (fun j hj b hb => sat_is_run s delta k W T htab.1 htab.2 T (Nat.lt_succ_self T) j hj b hb)
          js hjs hacc)))
  · intro h
    exact Exists.elim h fun c0 hc => by
      apply Exists.intro (ofRun delta k W c0)
      show cnfv (ofRun delta k W c0) (tab delta k W T ++ (posCl T js :: pinCl ps)) = true
      rw [cnfv_append]
      exact and_tt ((tab_iff _ delta k W T).2
          (And.intro (run_steps delta k W T c0) (run_bound delta k W T c0 hc.1)))
        (and_tt (posCl_of _ T js hc.2.2) ((pins_iff _ ps).2 hc.2.1))

end Found.Pnp287

#print axioms Found.Pnp287.posCl_to
#print axioms Found.Pnp287.posCl_of
#print axioms Found.Pnp287.any_congr
#print axioms Found.Pnp287.cook_levin_any

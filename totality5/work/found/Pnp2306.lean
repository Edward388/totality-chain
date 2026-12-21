/-
  T330 piece 2306. found/Pnp2306 -- all level automata of all registers as one neighbour check of a sorted list
  (cell 3, (S1')).

  A keyed event is a key (register, level) with an event (Pnp2305.Ev). A list of groups (key, events of that key in
  time order) is flattened into one keyed list. gchk ini checks a keyed list with one pass over neighbours: a first
  event, or an event whose key differs from its predecessor's, is checked against the initial bit ini of its key
  (okF); an event with the same key as its predecessor is checked against it (ok2). If the groups are nonempty and
  neighbouring groups have different keys (wfB), this one pass accepts exactly when every group passes its level
  automaton chkE from its initial bit (gchk_flat). So the record check of a run is: sort its events by (register,
  level, time), then compare neighbours.
    * kbeq, kbeq_self, tagL, flat, lastE, gp, gchk, allG, nonE, neqK, wfB, band_assoc, gp_group, gp_flat, gchk_flat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2305

namespace Found.Pnp2306

set_option autoImplicit false

open Found.Pnp2281 (beq_self)
open Found.Pnp2303 (and_true_iff)
open Found.Pnp2305 (Ev chkE okF ok2 pairs chkE_pairs)

def kbeq (a b : Nat × Nat) : Bool := Nat.beq a.1 b.1 && Nat.beq a.2 b.2

theorem kbeq_self (a : Nat × Nat) : kbeq a a = true := by
  show (Nat.beq a.1 a.1 && Nat.beq a.2 a.2) = true
  rw [beq_self, beq_self]
  rfl

def tagL (k : Nat × Nat) : List Ev -> List ((Nat × Nat) × Ev)
  | [] => []
  | e :: es => (k, e) :: tagL k es

def flat : List ((Nat × Nat) × List Ev) -> List ((Nat × Nat) × Ev)
  | [] => []
  | (k, es) :: gs => tagL k es ++ flat gs

def lastE : Ev -> List Ev -> Ev
  | e, [] => e
  | _, e :: es => lastE e es

def gp (ini : Nat × Nat -> Option Bool) : (Nat × Nat) × Ev -> List ((Nat × Nat) × Ev) -> Bool
  | _, [] => true
  | x, y :: t => (match kbeq x.1 y.1 with | true => ok2 x.2 y.2 | false => okF (ini y.1) y.2) && gp ini y t

def gchk (ini : Nat × Nat -> Option Bool) : List ((Nat × Nat) × Ev) -> Bool
  | [] => true
  | x :: t => okF (ini x.1) x.2 && gp ini x t

def allG (ini : Nat × Nat -> Option Bool) : List ((Nat × Nat) × List Ev) -> Bool
  | [] => true
  | (k, es) :: gs => chkE (ini k) es && allG ini gs

def nonE : List Ev -> Bool
  | [] => false
  | _ :: _ => true

def neqK : Option (Nat × Nat) -> Nat × Nat -> Bool
  | none, _ => true
  | some a, b => !(kbeq a b)

def wfB : Option (Nat × Nat) -> List ((Nat × Nat) × List Ev) -> Bool
  | _, [] => true
  | p, (k, es) :: gs => nonE es && neqK p k && wfB (some k) gs

theorem band_assoc (a b c : Bool) : ((a && b) && c) = (a && (b && c)) := by
  cases a with
  | true => rfl
  | false => rfl

theorem gp_group (ini : Nat × Nat -> Option Bool) (k : Nat × Nat) (R : List ((Nat × Nat) × Ev)) :
    forall (es : List Ev) (e : Ev), gp ini (k, e) (tagL k es ++ R) = (pairs e es && gp ini (k, lastE e es) R)
  | [], _ => rfl
  | e' :: es, e => by
    show ((match kbeq k k with | true => ok2 e e' | false => okF (ini k) e') && gp ini (k, e') (tagL k es ++ R)) =
      ((ok2 e e' && pairs e' es) && gp ini (k, lastE e' es) R)
    rw [kbeq_self, gp_group ini k R es e', band_assoc]

theorem not_true (b : Bool) (h : (!b) = true) : b = false := by
  cases b with
  | true => cases h
  | false => rfl

theorem gp_flat (ini : Nat × Nat -> Option Bool) : forall (gs : List ((Nat × Nat) × List Ev)) (x : (Nat × Nat) × Ev),
    wfB (some x.1) gs = true -> gp ini x (flat gs) = allG ini gs
  | [], _, _ => rfl
  | (k, []) :: gs, x, h => by
    have h1 : (nonE [] && neqK (some x.1) k && wfB (some k) gs) = true := h
    cases h1
  | (k, e :: es) :: gs, x, h => by
    have h1 : ((true && neqK (some x.1) k) && wfB (some k) gs) = true := h
    have ⟨h2, h3⟩ := (and_true_iff _ _).mp h1
    have hk : kbeq x.1 k = false := not_true _ ((and_true_iff _ _).mp h2).2
    show ((match kbeq x.1 k with | true => ok2 x.2 e | false => okF (ini k) e) &&
        gp ini (k, e) (tagL k es ++ flat gs)) = (chkE (ini k) (e :: es) && allG ini gs)
    rw [hk, gp_group, chkE_pairs, gp_flat ini gs (k, lastE e es) h3, band_assoc]

theorem gchk_flat (ini : Nat × Nat -> Option Bool) (gs : List ((Nat × Nat) × List Ev)) (h : wfB none gs = true) :
    gchk ini (flat gs) = allG ini gs := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    cases g with
    | mk k es =>
      cases es with
      | nil =>
        have h1 : (nonE [] && neqK none k && wfB (some k) gs) = true := h
        cases h1
      | cons e es =>
        have h1 : ((true && true) && wfB (some k) gs) = true := h
        have h3 : wfB (some k) gs = true := h1
        show (okF (ini k) e && gp ini (k, e) (tagL k es ++ flat gs)) = (chkE (ini k) (e :: es) && allG ini gs)
        rw [gp_group, chkE_pairs, gp_flat ini gs (k, lastE e es) h3, band_assoc]

end Found.Pnp2306
#print axioms Found.Pnp2306.kbeq
#print axioms Found.Pnp2306.kbeq_self
#print axioms Found.Pnp2306.tagL
#print axioms Found.Pnp2306.flat
#print axioms Found.Pnp2306.lastE
#print axioms Found.Pnp2306.gp
#print axioms Found.Pnp2306.gchk
#print axioms Found.Pnp2306.allG
#print axioms Found.Pnp2306.nonE
#print axioms Found.Pnp2306.neqK
#print axioms Found.Pnp2306.wfB
#print axioms Found.Pnp2306.band_assoc
#print axioms Found.Pnp2306.gp_group
#print axioms Found.Pnp2306.not_true
#print axioms Found.Pnp2306.gp_flat
#print axioms Found.Pnp2306.gchk_flat

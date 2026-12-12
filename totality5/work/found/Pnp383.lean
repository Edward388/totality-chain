/-
  T330 piece 383. found/Pnp383 -- layered circuits whose bottom gates are DNFs and CNFs, the
  switch of every bottom gate under a restriction, and the collapse of an AND of CNFs (OR of DNFs)
  into one CNF (DNF) (route W: forty-sixth piece, the depth induction for bounded-depth circuits).

  LC is a circuit with unbounded fan-in OR and AND gates whose leaves are DNFs or CNFs (evC). Under
  a restriction rho, sw rho replaces every DNF leaf by its narrow CNF and every CNF leaf by its
  narrow DNF (Pnp381.cnfOf, dnfOf); on every assignment consistent with rho the value does not
  change (ev_sw, from Pnp378). col merges an AND gate all of whose children are CNF leaves into one
  CNF leaf and an OR gate all of whose children are DNF leaves into one DNF leaf, bottom up; the
  value does not change (ev_col). Applied after sw, col removes one level of the circuit: this is
  the step that the depth induction repeats.
    * LC, evC, evCO, evCA, sw, swL, allCnf, allDnf, mergeA, mergeO, col, colL;
    * ev_sw, evO_sw, evA_sw, evalCNF_cat, evalDNF_cat, all_cnf_ev, all_dnf_ev, ev_mergeA,
      ev_mergeO, ev_col, evO_col, evA_col.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp382

namespace Found.Pnp383

open Found.RootComp (CNF evalCNF)
open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp378 (dnf_to_cnf cnf_to_dnf)
open Found.Pnp87 (evalCNF_app)
open Found.Pnp381 (cnfOf dnfOf catC catD evalDNF_app)

/-- A layered circuit: OR and AND gates of unbounded fan-in over DNF and CNF leaves. -/
inductive LC : Type where
  | dnf : DNF -> LC
  | cnf : CNF -> LC
  | orL : List LC -> LC
  | andL : List LC -> LC

mutual
def evC (a : Nat -> Bool) : LC -> Bool
  | .dnf D => evalDNF a D
  | .cnf C => evalCNF a C
  | .orL l => evCO a l
  | .andL l => evCA a l
def evCO (a : Nat -> Bool) : List LC -> Bool
  | [] => false
  | f :: l => evC a f || evCO a l
def evCA (a : Nat -> Bool) : List LC -> Bool
  | [] => true
  | f :: l => evC a f && evCA a l
end

mutual
/-- Switch every leaf: a DNF to its narrow CNF, a CNF to its narrow DNF. -/
def sw (rho : Nat -> Option Bool) : LC -> LC
  | .dnf D => .cnf (cnfOf rho D)
  | .cnf C => .dnf (dnfOf rho C)
  | .orL l => .orL (swL rho l)
  | .andL l => .andL (swL rho l)
def swL (rho : Nat -> Option Bool) : List LC -> List LC
  | [] => []
  | f :: l => sw rho f :: swL rho l
end

mutual
theorem ev_sw (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall f : LC, evC a (sw rho f) = evC a f
  | .dnf D => (dnf_to_cnf a D rho hc)
  | .cnf C => (cnf_to_dnf a C rho hc)
  | .orL l => evO_sw a rho hc l
  | .andL l => evA_sw a rho hc l
theorem evO_sw (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall l : List LC, evCO a (swL rho l) = evCO a l
  | [] => rfl
  | f :: l => by
    show (evC a (sw rho f) || evCO a (swL rho l)) = (evC a f || evCO a l)
    rw [ev_sw a rho hc f, evO_sw a rho hc l]
theorem evA_sw (a : Nat -> Bool) (rho : Nat -> Option Bool) (hc : Cons a rho) :
    forall l : List LC, evCA a (swL rho l) = evCA a l
  | [] => rfl
  | f :: l => by
    show (evC a (sw rho f) && evCA a (swL rho l)) = (evC a f && evCA a l)
    rw [ev_sw a rho hc f, evA_sw a rho hc l]
end

/-- The CNFs of a list all of whose members are CNF leaves. -/
def allCnf : List LC -> Option (List CNF)
  | [] => some []
  | .cnf C :: l => (allCnf l).map (fun Cs => C :: Cs)
  | .dnf _ :: _ => none
  | .orL _ :: _ => none
  | .andL _ :: _ => none

/-- The DNFs of a list all of whose members are DNF leaves. -/
def allDnf : List LC -> Option (List DNF)
  | [] => some []
  | .dnf D :: l => (allDnf l).map (fun Ds => D :: Ds)
  | .cnf _ :: _ => none
  | .orL _ :: _ => none
  | .andL _ :: _ => none

def mergeA (l : List LC) : LC :=
  match allCnf l with
  | some Cs => .cnf (catC Cs)
  | none => .andL l

def mergeO (l : List LC) : LC :=
  match allDnf l with
  | some Ds => .dnf (catD Ds)
  | none => .orL l

mutual
/-- Collapse, bottom up, AND gates of CNF leaves and OR gates of DNF leaves. -/
def col : LC -> LC
  | .dnf D => .dnf D
  | .cnf C => .cnf C
  | .orL l => mergeO (colL l)
  | .andL l => mergeA (colL l)
def colL : List LC -> List LC
  | [] => []
  | f :: l => col f :: colL l
end

theorem evalCNF_cat (a : Nat -> Bool) : forall Cs : List CNF,
    evalCNF a (catC Cs) = evCA a (Cs.map LC.cnf)
  | [] => rfl
  | C :: Cs => by
    show evalCNF a (C ++ catC Cs) = (evalCNF a C && evCA a (Cs.map LC.cnf))
    rw [evalCNF_app, evalCNF_cat a Cs]

theorem evalDNF_cat (a : Nat -> Bool) : forall Ds : List DNF,
    evalDNF a (catD Ds) = evCO a (Ds.map LC.dnf)
  | [] => rfl
  | D :: Ds => by
    show evalDNF a (D ++ catD Ds) = (evalDNF a D || evCO a (Ds.map LC.dnf))
    rw [evalDNF_app, evalDNF_cat a Ds]

theorem all_cnf_ev : forall (l : List LC) (Cs : List CNF), allCnf l = some Cs -> Cs.map LC.cnf = l
  | [], Cs, h => by
    have e : some ([] : List CNF) = some Cs := h
    cases e
    rfl
  | .cnf C :: l, Cs, h => by
    cases e : allCnf l with
    | none =>
      have h' : (allCnf l).map (fun Cs => C :: Cs) = some Cs := h
      rw [e] at h'
      cases h'
    | some Cs' =>
      have h' : (allCnf l).map (fun Cs => C :: Cs) = some Cs := h
      rw [e] at h'
      cases h'
      show LC.cnf C :: Cs'.map LC.cnf = LC.cnf C :: l
      rw [all_cnf_ev l Cs' e]
  | .dnf _ :: _, _, h => by cases h
  | .orL _ :: _, _, h => by cases h
  | .andL _ :: _, _, h => by cases h

theorem all_dnf_ev : forall (l : List LC) (Ds : List DNF), allDnf l = some Ds -> Ds.map LC.dnf = l
  | [], Ds, h => by
    have e : some ([] : List DNF) = some Ds := h
    cases e
    rfl
  | .dnf D :: l, Ds, h => by
    cases e : allDnf l with
    | none =>
      have h' : (allDnf l).map (fun Ds => D :: Ds) = some Ds := h
      rw [e] at h'
      cases h'
    | some Ds' =>
      have h' : (allDnf l).map (fun Ds => D :: Ds) = some Ds := h
      rw [e] at h'
      cases h'
      show LC.dnf D :: Ds'.map LC.dnf = LC.dnf D :: l
      rw [all_dnf_ev l Ds' e]
  | .cnf _ :: _, _, h => by cases h
  | .orL _ :: _, _, h => by cases h
  | .andL _ :: _, _, h => by cases h

theorem ev_mergeA (a : Nat -> Bool) (l : List LC) : evC a (mergeA l) = evCA a l := by
  unfold mergeA
  cases e : allCnf l with
  | none => rfl
  | some Cs =>
    show evalCNF a (catC Cs) = evCA a l
    rw [evalCNF_cat, all_cnf_ev l Cs e]

theorem ev_mergeO (a : Nat -> Bool) (l : List LC) : evC a (mergeO l) = evCO a l := by
  unfold mergeO
  cases e : allDnf l with
  | none => rfl
  | some Ds =>
    show evalDNF a (catD Ds) = evCO a l
    rw [evalDNF_cat, all_dnf_ev l Ds e]

mutual
theorem ev_col (a : Nat -> Bool) : forall f : LC, evC a (col f) = evC a f
  | .dnf _ => rfl
  | .cnf _ => rfl
  | .orL l => by
    show evC a (mergeO (colL l)) = evCO a l
    rw [ev_mergeO, evO_col a l]
  | .andL l => by
    show evC a (mergeA (colL l)) = evCA a l
    rw [ev_mergeA, evA_col a l]
theorem evO_col (a : Nat -> Bool) : forall l : List LC, evCO a (colL l) = evCO a l
  | [] => rfl
  | f :: l => by
    show (evC a (col f) || evCO a (colL l)) = (evC a f || evCO a l)
    rw [ev_col a f, evO_col a l]
theorem evA_col (a : Nat -> Bool) : forall l : List LC, evCA a (colL l) = evCA a l
  | [] => rfl
  | f :: l => by
    show (evC a (col f) && evCA a (colL l)) = (evC a f && evCA a l)
    rw [ev_col a f, evA_col a l]
end

end Found.Pnp383

#print axioms Found.Pnp383.ev_sw
#print axioms Found.Pnp383.evO_sw
#print axioms Found.Pnp383.evA_sw
#print axioms Found.Pnp383.evalCNF_cat
#print axioms Found.Pnp383.evalDNF_cat
#print axioms Found.Pnp383.all_cnf_ev
#print axioms Found.Pnp383.all_dnf_ev
#print axioms Found.Pnp383.ev_mergeA
#print axioms Found.Pnp383.ev_mergeO
#print axioms Found.Pnp383.ev_col
#print axioms Found.Pnp383.evO_col
#print axioms Found.Pnp383.evA_col

/-
  T330 piece 456. found/Pnp456 -- replacing the DNF leaves of a layered circuit by given leaves
  in order (route W, algorithmic side: the depth reduction of Impagliazzo, Matthews and Paturi
  2012, Lemma 3.4: on a region, the bottom DNFs are replaced by the outputs of the switching
  algorithm).

  subL f os replaces the DNF leaves of f, from left to right, by the members of os and returns the
  unused rest. AllD f says that every leaf of f is a DNF leaf. If the values of os at a are the
  values of the DNF leaves of f (Pnp385.lvD) at a, then the circuit with the leaves replaced has the
  value of f at a and exactly the leaves os are used (sub_ev, subL_ev). The values of an OR or AND
  gate depend only on the values of its children (evCO_congr, evCA_congr).
    * AllD, AllDL, subL, subLL;
    * app_assoc', map_app', split_map, evCO_congr, evCA_congr, sub_ev, subL_ev.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp455
import found.Pnp337
import found.Pnp383
import found.Pnp385

namespace Found.Pnp456

open Found.Pnp337 (DNF evalDNF)
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp385 (lvD lvDL)

mutual
def AllD : LC -> Prop
  | .dnf _ => True
  | .cnf _ => False
  | .orL l => AllDL l
  | .andL l => AllDL l
def AllDL : List LC -> Prop
  | [] => True
  | f :: l => AllD f /\ AllDL l
end

mutual
/-- Replace the DNF leaves of f in order by the members of os; return the rest. -/
def subL : LC -> List LC -> LC × List LC
  | .dnf D, [] => (.dnf D, [])
  | .dnf _, o :: os => (o, os)
  | .cnf C, os => (.cnf C, os)
  | .orL l, os => (.orL (subLL l os).1, (subLL l os).2)
  | .andL l, os => (.andL (subLL l os).1, (subLL l os).2)
def subLL : List LC -> List LC -> List LC × List LC
  | [], os => ([], os)
  | f :: l, os => ((subL f os).1 :: (subLL l (subL f os).2).1, (subLL l (subL f os).2).2)
end

theorem app_assoc' {α : Type} : forall (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem map_app' {α β : Type} (g : α -> β) : forall (a b : List α), (a ++ b).map g = a.map g ++ b.map g
  | [], _ => rfl
  | x :: a, b => congrArg (List.cons (g x)) (map_app' g a b)

theorem split_map {α β : Type} (g : α -> β) : forall (A B : List β) (os : List α), os.map g = A ++ B ->
    Exists fun o1 : List α => Exists fun o2 : List α => os = o1 ++ o2 /\ o1.map g = A /\ o2.map g = B
  | [], _, os, h => ⟨[], os, rfl, rfl, h⟩
  | _ :: _, _, [], h => by cases h
  | y :: A, B, o :: os, h => by
    injection h with hy h'
    obtain ⟨o1, o2, e, h1, h2⟩ := split_map g A B os h'
    refine ⟨o :: o1, o2, ?_, ?_, h2⟩
    · exact congrArg (List.cons o) e
    · show g o :: o1.map g = y :: A
      rw [hy, h1]

theorem evCO_congr (a : Nat -> Bool) : forall (l1 l2 : List LC), l1.map (evC a) = l2.map (evC a) ->
    evCO a l1 = evCO a l2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: l1, y :: l2, h => by
    injection h with h1 h2
    show (evC a x || evCO a l1) = (evC a y || evCO a l2)
    rw [h1, evCO_congr a l1 l2 h2]

theorem evCA_congr (a : Nat -> Bool) : forall (l1 l2 : List LC), l1.map (evC a) = l2.map (evC a) ->
    evCA a l1 = evCA a l2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: l1, y :: l2, h => by
    injection h with h1 h2
    show (evC a x && evCA a l1) = (evC a y && evCA a l2)
    rw [h1, evCA_congr a l1 l2 h2]

mutual
/-- Replacing the DNF leaves by leaves with the same values keeps the value and uses exactly os. -/
theorem sub_ev (a : Nat -> Bool) : forall (f : LC) (os rest : List LC), AllD f ->
    os.map (evC a) = (lvD f).map (evalDNF a) ->
    evC a (subL f (os ++ rest)).1 = evC a f /\ (subL f (os ++ rest)).2 = rest
  | .dnf D, [], _, _, h => by cases h
  | .dnf D, o :: os, rest, _, h => by
    injection h with h1 h2
    cases os with
    | nil => exact ⟨h1, rfl⟩
    | cons _ _ => cases h2
  | .cnf _, _, _, hd, _ => False.elim hd
  | .orL l, os, rest, hd, h => by
    have r := subL_ev a l os rest hd h
    refine ⟨?_, r.2⟩
    show evCO a (subLL l (os ++ rest)).1 = evCO a l
    exact evCO_congr a _ _ r.1
  | .andL l, os, rest, hd, h => by
    have r := subL_ev a l os rest hd h
    refine ⟨?_, r.2⟩
    show evCA a (subLL l (os ++ rest)).1 = evCA a l
    exact evCA_congr a _ _ r.1
theorem subL_ev (a : Nat -> Bool) : forall (l : List LC) (os rest : List LC), AllDL l ->
    os.map (evC a) = (lvDL l).map (evalDNF a) ->
    (subLL l (os ++ rest)).1.map (evC a) = l.map (evC a) /\ (subLL l (os ++ rest)).2 = rest
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h => by cases h
  | f :: l, os, rest, hd, h => by
    have h' : os.map (evC a) = (lvD f).map (evalDNF a) ++ (lvDL l).map (evalDNF a) := by
      rw [h]; exact map_app' _ (lvD f) (lvDL l)
    obtain ⟨o1, o2, e, h1, h2⟩ := split_map _ _ _ os h'
    rw [e, app_assoc']
    have r1 := sub_ev a f o1 (o2 ++ rest) hd.1 h1
    have r2 := subL_ev a l o2 rest hd.2 h2
    show (evC a (subL f (o1 ++ (o2 ++ rest))).1 ::
        (subLL l (subL f (o1 ++ (o2 ++ rest))).2).1.map (evC a)) = evC a f :: l.map (evC a) /\
      (subLL l (subL f (o1 ++ (o2 ++ rest))).2).2 = rest
    rw [r1.2, r1.1, r2.1, r2.2]
    exact ⟨rfl, rfl⟩
end

end Found.Pnp456

#print axioms Found.Pnp456.app_assoc'
#print axioms Found.Pnp456.map_app'
#print axioms Found.Pnp456.split_map
#print axioms Found.Pnp456.evCO_congr
#print axioms Found.Pnp456.evCA_congr
#print axioms Found.Pnp456.sub_ev
#print axioms Found.Pnp456.subL_ev

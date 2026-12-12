/-
  T330 piece 487. found/Pnp487 -- conjoining a CNF into a layered circuit without adding a level
  (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3: the width-k CNF
  constraints of a region are carried into the next-level circuit, whose bottom layer is CNFs).

  addC C f pushes the CNF C down f: into the first child of an AND gate, into every child of an
  OR gate, and appended to every CNF leaf it reaches. When every leaf of f is a CNF, the value of
  addC C f is the value of f and of C (ev_addC); the layered shape is kept (lay_addC).
    * addC, addCO, addCA;
    * evalCNF_app, mem_addCO, ev_addC, evO_addC, evA_addC, lay_addC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp460
import found.Pnp383
import found.Pnp384

namespace Found.Pnp487

open Found.RootComp (CNF evalCNF)
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp384 (Lay)
open Found.Pnp460 (AllC AllCL)

mutual
/-- Push the CNF C down the circuit. -/
def addC (C : CNF) : LC -> LC
  | .dnf D => .dnf D
  | .cnf C' => .cnf (C' ++ C)
  | .orL l => .orL (addCO C l)
  | .andL l => .andL (addCA C l)
/-- Into every child of an OR gate. -/
def addCO (C : CNF) : List LC -> List LC
  | [] => []
  | f :: l => addC C f :: addCO C l
/-- Into the first child of an AND gate (a new CNF child when there is none). -/
def addCA (C : CNF) : List LC -> List LC
  | [] => [.cnf C]
  | f :: l => addC C f :: l
end

theorem evalCNF_app (a : Nat -> Bool) : forall C1 C2 : CNF, evalCNF a (C1 ++ C2) = (evalCNF a C1 && evalCNF a C2)
  | [], _ => rfl
  | c :: C1, C2 => by
    show (Found.RootComp.evalClause a c && evalCNF a (C1 ++ C2)) =
      ((Found.RootComp.evalClause a c && evalCNF a C1) && evalCNF a C2)
    rw [evalCNF_app a C1 C2]
    cases Found.RootComp.evalClause a c <;> rfl

theorem mem_addCO (C : CNF) : forall (l : List LC) (x : LC), x ∈ addCO C l -> Exists fun y => y ∈ l /\ x = addC C y
  | [], _, h => nomatch h
  | f :: l, x, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => exact ⟨f, List.Mem.head l, e⟩
    | inr h' =>
      obtain ⟨y, hy, e⟩ := mem_addCO C l x h'
      exact ⟨y, List.Mem.tail f hy, e⟩

mutual
/-- With CNF leaves only, addC C f is f and C. -/
theorem ev_addC (a : Nat -> Bool) (C : CNF) : forall f : LC, AllC f -> evC a (addC C f) = (evC a f && evalCNF a C)
  | .dnf _, h => False.elim h
  | .cnf C', _ => evalCNF_app a C' C
  | .orL l, h => evO_addC a C l h
  | .andL l, h => evA_addC a C l h
theorem evO_addC (a : Nat -> Bool) (C : CNF) : forall l : List LC, AllCL l ->
    evCO a (addCO C l) = (evCO a l && evalCNF a C)
  | [], _ => rfl
  | f :: l, h => by
    show (evC a (addC C f) || evCO a (addCO C l)) = ((evC a f || evCO a l) && evalCNF a C)
    rw [ev_addC a C f h.1, evO_addC a C l h.2]
    cases evC a f <;> cases evCO a l <;> cases evalCNF a C <;> rfl
theorem evA_addC (a : Nat -> Bool) (C : CNF) : forall l : List LC, AllCL l ->
    evCA a (addCA C l) = (evCA a l && evalCNF a C)
  | [], _ => by
    show (evalCNF a C && true) = (true && evalCNF a C)
    cases evalCNF a C <;> rfl
  | f :: l, h => by
    show (evC a (addC C f) && evCA a l) = ((evC a f && evCA a l) && evalCNF a C)
    rw [ev_addC a C f h.1]
    cases evC a f <;> cases evCA a l <;> cases evalCNF a C <;> rfl
end

/-- The layered shape is kept. -/
theorem lay_addC (C : CNF) : forall (t : Nat) (b : Bool) (f : LC), Lay t b f -> Lay t b (addC C f)
  | 0, true, f, h => by
    obtain ⟨D, e⟩ := h
    rw [e]
    exact ⟨D, rfl⟩
  | 0, false, f, h => by
    obtain ⟨C', e⟩ := h
    rw [e]
    exact ⟨C' ++ C, rfl⟩
  | t + 1, true, f, h => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    refine ⟨addC C g, addCO C l, rfl, fun x hx => ?_⟩
    obtain ⟨y, hy, ex⟩ := mem_addCO C (g :: l) x hx
    rw [ex]
    exact lay_addC C t false y (hl y hy)
  | t + 1, false, f, h => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    refine ⟨addC C g, l, rfl, fun x hx => ?_⟩
    cases Found.Pnp115.mem_cons_cases hx with
    | inl ex =>
      rw [ex]
      exact lay_addC C t true g (hl g (List.Mem.head l))
    | inr hx' => exact hl x (List.Mem.tail g hx')

end Found.Pnp487

#print axioms Found.Pnp487.evalCNF_app
#print axioms Found.Pnp487.mem_addCO
#print axioms Found.Pnp487.ev_addC
#print axioms Found.Pnp487.evO_addC
#print axioms Found.Pnp487.evA_addC
#print axioms Found.Pnp487.lay_addC

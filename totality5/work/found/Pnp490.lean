/-
  T330 piece 490. found/Pnp490 -- conjoining a CNF into a layered circuit with DNF leaves, without
  adding a level (route W, algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the
  dual of Pnp487 for the levels whose bottom layer is DNFs).

  Above DNF leaves the gates are ANDs, and a clause is a DNF of one-literal terms (clD). addD C s f
  pushes C down a circuit of depth s: into the first child of an AND gate, into every child of an
  OR gate, and at an AND gate of depth one it adds the clauses of C as DNF children. For a layered
  circuit of depth s + 1 with DNF leaves (kd (s + 1) b = true), the value of addD is the value of f
  and of C (ev_addD) and the layered shape is kept (lay_addD).
    * clD, cDs, addD;
    * clD_ev, evCA_app, cDs_ev, evCO_map, ev_addD, lay_addD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp487
import found.Pnp461
import found.Pnp337
import found.Pnp383
import found.Pnp384

namespace Found.Pnp490

open Found.RootComp (CNF Clause evalCNF evalClause evalLit)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp384 (Lay)
open Found.Pnp461 (kd)

/-- A clause as a DNF of one-literal terms. -/
def clD (c : Clause) : DNF := c.map (fun l => [l])

def cDs (C : CNF) : List LC := C.map (fun c => .dnf (clD c))

/-- Push the CNF C down a circuit of depth s with DNF leaves. -/
def addD (C : CNF) : Nat -> LC -> LC
  | 0, f => f
  | s + 1, f => match f with
    | .andL l => .andL (match s, l with
      | 0, l => l ++ cDs C
      | _ + 1, [] => []
      | _ + 1, g :: l => addD C s g :: l)
    | .orL l => .orL (l.map (addD C s))
    | .dnf D => .dnf D
    | .cnf C' => .cnf C'

theorem clD_ev (a : Nat -> Bool) : forall c : Clause, evalDNF a (clD c) = evalClause a c
  | [] => rfl
  | l :: c => by
    show ((evalLit a l && true) || evalDNF a (clD c)) = (evalLit a l || evalClause a c)
    rw [clD_ev a c]
    cases evalLit a l <;> rfl

theorem evCA_app (a : Nat -> Bool) : forall l1 l2 : List LC, evCA a (l1 ++ l2) = (evCA a l1 && evCA a l2)
  | [], _ => rfl
  | f :: l1, l2 => by
    show (evC a f && evCA a (l1 ++ l2)) = ((evC a f && evCA a l1) && evCA a l2)
    rw [evCA_app a l1 l2]
    cases evC a f <;> rfl

theorem cDs_ev (a : Nat -> Bool) : forall C : CNF, evCA a (cDs C) = evalCNF a C
  | [] => rfl
  | c :: C => by
    show (evalDNF a (clD c) && evCA a (cDs C)) = (evalClause a c && evalCNF a C)
    rw [clD_ev, cDs_ev a C]

theorem evCO_map (a : Nat -> Bool) (h : LC -> LC) (c : Bool) : forall L : List LC,
    (forall x, x ∈ L -> evC a (h x) = (evC a x && c)) -> evCO a (L.map h) = (evCO a L && c)
  | [], _ => rfl
  | x :: L, hx => by
    show (evC a (h x) || evCO a (L.map h)) = ((evC a x || evCO a L) && c)
    rw [hx x (List.Mem.head L), evCO_map a h c L (fun y hy => hx y (List.Mem.tail x hy))]
    cases evC a x <;> cases evCO a L <;> cases c <;> rfl

/-- With DNF leaves, addD C is f and C. -/
theorem ev_addD (a : Nat -> Bool) (C : CNF) : forall (s : Nat) (b : Bool) (f : LC),
    Lay (s + 1) b f -> kd (s + 1) b = true -> evC a (addD C (s + 1) f) = (evC a f && evalCNF a C)
  | 0, false, f, h, _ => by
    obtain ⟨g, l, e, _⟩ := h
    rw [e]
    show evCA a ((g :: l) ++ cDs C) = (evCA a (g :: l) && evalCNF a C)
    rw [evCA_app, cDs_ev]
  | s + 1, false, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show (evC a (addD C (s + 1) g) && evCA a l) = ((evC a g && evCA a l) && evalCNF a C)
    rw [ev_addD a C s true g (hl g (List.Mem.head l)) hk]
    cases evC a g <;> cases evCA a l <;> cases evalCNF a C <;> rfl
  | 0, true, _, _, hk => nomatch hk
  | s + 1, true, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    show evCO a ((g :: l).map (addD C (s + 1))) = (evCO a (g :: l) && evalCNF a C)
    exact evCO_map a _ _ (g :: l) (fun x hx => ev_addD a C s false x (hl x hx) hk)

theorem lay_addD (C : CNF) : forall (s : Nat) (b : Bool) (f : LC),
    Lay (s + 1) b f -> kd (s + 1) b = true -> Lay (s + 1) b (addD C (s + 1) f)
  | 0, false, f, h, _ => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    refine ⟨g, l ++ cDs C, rfl, fun x hx => ?_⟩
    have hx' : x ∈ (g :: l) ++ cDs C := hx
    cases Found.Pnp362.mem_app_inv _ _ hx' with
    | inl h1 => exact hl x h1
    | inr h2 =>
      obtain ⟨c, _, ec⟩ := Found.Pnp369.mem_map_inv _ _ x h2
      exact ⟨clD c, ec⟩
  | s + 1, false, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    refine ⟨addD C (s + 1) g, l, rfl, fun x hx => ?_⟩
    cases Found.Pnp115.mem_cons_cases hx with
    | inl ex =>
      rw [ex]
      exact lay_addD C s true g (hl g (List.Mem.head l)) hk
    | inr hx' => exact hl x (List.Mem.tail g hx')
  | 0, true, _, _, hk => nomatch hk
  | s + 1, true, f, h, hk => by
    obtain ⟨g, l, e, hl⟩ := h
    rw [e]
    refine ⟨addD C (s + 1) g, l.map (addD C (s + 1)), rfl, fun x hx => ?_⟩
    have hx' : x ∈ (g :: l).map (addD C (s + 1)) := hx
    obtain ⟨y, hy, ey⟩ := Found.Pnp369.mem_map_inv _ _ x hx'
    rw [ey]
    exact lay_addD C s false y (hl y hy) hk

end Found.Pnp490

#print axioms Found.Pnp490.clD_ev
#print axioms Found.Pnp490.evCA_app
#print axioms Found.Pnp490.cDs_ev
#print axioms Found.Pnp490.evCO_map
#print axioms Found.Pnp490.ev_addD
#print axioms Found.Pnp490.lay_addD

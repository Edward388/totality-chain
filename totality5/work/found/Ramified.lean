/-
  T212. found/Ramified — Russell's ramified type theory (Principia) as a
  point of the chart: simple types built by the power operation (Ω^(-)),
  and orders on top of them.
  * Syntax: ramified types (individuals; predicates of a given order over a
    list of argument types, the order exceeding the orders of the
    arguments); erasure of orders gives simple types (the HOL point, T205).
  * Semantics over a domain D: a cumulative hierarchy of predicate levels
    Pr n ⊆ (D → Prop), each level closed under the predicative comprehension
    of the next (formulas quantifying only over lower levels).
  * Axiom of Reducibility: every predicate of any order is coextensive with
    one of order 0.  Under it, quantifying over any order is the same as
    quantifying over order 0: the hierarchy collapses to the simple theory.
  * Without it the hierarchy can be strict: over Bool, with order 0 the
    constant predicates and order 1 all predicates, reducibility fails.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Ramified

/-! ## syntax -/

/-- simple types: individuals and predicates over lists of types -/
inductive STy where
  | ind : STy
  | pred : List STy → STy

/-- ramified types: predicates carry an order -/
inductive RTy where
  | ind : RTy
  | pred : Nat → List RTy → RTy

/-- order of a ramified type -/
def ord : RTy → Nat
  | .ind => 0
  | .pred n _ => n

-- well-formed: each predicate's order exceeds the orders of its arguments
mutual
def WF : RTy → Prop
  | .ind => True
  | .pred n ts => WFL n ts

def WFL (n : Nat) : List RTy → Prop
  | [] => True
  | t :: ts => WF t ∧ ord t < n ∧ WFL n ts
end

/-- a well-formed predicate of order 1 over individuals -/
theorem wf_example : WF (.pred 1 [.ind, .ind]) := ⟨trivial, Nat.zero_lt_one, trivial, Nat.zero_lt_one, trivial⟩

mutual
/-- erasing orders: the simple type underneath -/
def erase : RTy → STy
  | .ind => .ind
  | .pred _ ts => .pred (eraseL ts)

def eraseL : List RTy → List STy
  | [] => []
  | t :: ts => erase t :: eraseL ts
end

/-- erasure forgets the order: predicates of different orders over the same arguments
  have the same simple type -/
theorem erase_order (n m : Nat) (ts : List RTy) : erase (.pred n ts) = erase (.pred m ts) := rfl

/-! ## semantics: a hierarchy of predicate levels -/

/-- a ramified hierarchy of unary predicates on D -/
structure Hier (D : Type) where
  Pr : Nat → (D → Prop) → Prop
  cum : ∀ n F, Pr n F → Pr (n + 1) F
  /-- predicative comprehension: quantifying over level n gives a predicate of level n + 1 -/
  compAll : ∀ n (R : (D → Prop) → D → Prop), Pr (n + 1) (fun x => ∀ F, Pr n F → R F x)
  compEx : ∀ n (R : (D → Prop) → D → Prop), Pr (n + 1) (fun x => ∃ F, Pr n F ∧ R F x)

/-- coextensive predicates -/
def Coext {D : Type} (F G : D → Prop) : Prop := ∀ x, F x ↔ G x

/-- the Axiom of Reducibility -/
def Reducibility {D : Type} (H : Hier D) : Prop := ∀ n F, H.Pr n F → ∃ G, H.Pr 0 G ∧ Coext F G

/-- predicates respecting coextension (extensional properties of predicates) -/
def Ext {D : Type} (P : (D → Prop) → Prop) : Prop := ∀ F G, Coext F G → P F → P G

/-- under reducibility, quantifying over any order is quantifying over order 0 -/
theorem collapse_all {D : Type} (H : Hier D) (hR : Reducibility H) (P : (D → Prop) → Prop) (hP : Ext P) (n : Nat) :
    (∀ F, H.Pr n F → P F) ↔ (∀ G, H.Pr 0 G → P G) :=
  ⟨fun h G hG => h G (lift0 n G hG),
   fun h F hF => match hR n F hF with
    | ⟨G, hG, hc⟩ => hP G F (fun x => (hc x).symm) (h G hG)⟩
where
  lift0 : ∀ n (G : D → Prop), H.Pr 0 G → H.Pr n G
    | 0, _, hG => hG
    | n + 1, G, hG => H.cum n G (lift0 n G hG)

theorem collapse_ex {D : Type} (H : Hier D) (hR : Reducibility H) (P : (D → Prop) → Prop) (hP : Ext P) (n : Nat) :
    (∃ F, H.Pr n F ∧ P F) ↔ (∃ G, H.Pr 0 G ∧ P G) :=
  ⟨fun ⟨F, hF, p⟩ => match hR n F hF with
    | ⟨G, hG, hc⟩ => ⟨G, hG, hP F G hc p⟩,
   fun ⟨G, hG, p⟩ => ⟨G, collapse_all.lift0 H n G hG, p⟩⟩

/-! ## a strict hierarchy: reducibility can fail -/

/-- order 0: the constant predicates on Bool; higher orders: all predicates -/
def boolHier : Hier Bool where
  Pr n F := match n with
    | 0 => Coext F (fun _ => True) ∨ Coext F (fun _ => False)
    | _ + 1 => True
  cum n _ _ := match n with
    | 0 => trivial
    | _ + 1 => trivial
  compAll _ _ := trivial
  compEx _ _ := trivial

theorem bool_not_reducible : ¬ Reducibility boolHier :=
  fun h => match h 1 (fun b => b = true) trivial with
  | ⟨_, .inl hT, hc⟩ => Bool.noConfusion ((hc false).2 ((hT false).2 trivial))
  | ⟨_, .inr hF, hc⟩ => (hF true).1 ((hc true).1 rfl)

end Ramified

end Found

#print axioms Found.Ramified.erase_order
#print axioms Found.Ramified.wf_example
#print axioms Found.Ramified.collapse_all
#print axioms Found.Ramified.collapse_ex
#print axioms Found.Ramified.boolHier
#print axioms Found.Ramified.bool_not_reducible

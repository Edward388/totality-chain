/-
  T117, line games <-> linear logic. found/GameLL — a game model of linear
  logic through one-move (Blass) games:
  * a one-move game: the proponent picks u : U, the opponent answers x : X,
    the proponent wins iff α u x; the proponent wins the game iff
    ∃ u ∀ x α u x (a winning first move);
  * a strategy for A ⊸ B (the proponent plays B while borrowing A, copying
    the opponent's B-answer back into A) is exactly a Dial morphism; strategies
    compose (the category of games and strategies is Dial, found/Dialectica);
  * winning is preserved: a strategy for A ⊸ B maps winning moves of A to
    winning moves of B;
  * tensor: A ⊗ B is won if both are (and conversely when counter-moves
    exist); the unit is won; the linear
    implication game A ⊸ B is won iff a strategy A → B exists; & is won iff
    both components are;
  * so the symmetric monoidal closed structure with products and the
    exponential of found/DialLL is a game model of intuitionistic linear logic.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DialLL

namespace Found

namespace GameLL

open Dial DialLL

universe u

/-- the proponent wins the one-move game A -/
def Won (A : Obj.{u}) : Prop := ∃ u, ∀ x, A.α u x

/-- a strategy maps winning first moves to winning first moves -/
theorem strategy_wins {A B : Obj.{u}} (s : H A B) (h : Won A) : Won B :=
  match h with
  | ⟨u, hu⟩ => ⟨s.f u, fun y => s.cond u y (hu (s.F u y))⟩

/-- composition of strategies is composition in Dial -/
theorem comp_wins {A B C : Obj.{u}} (s : H A B) (t : H B C) (h : Won A) : Won C :=
  strategy_wins (cmp s t) h

/-- if both games are won, so is their tensor -/
theorem won_tens {A B : Obj.{u}} (ha : Won A) (hb : Won B) : Won (tens A B) :=
  match ha, hb with
  | ⟨u, hu⟩, ⟨v, hv⟩ => ⟨(u, v), fun x => ⟨hu x.1, hv x.2⟩⟩

/-- conversely, with counter-moves available in both games -/
theorem won_tens_inv {A B : Obj.{u}} (x0 : A.X) (y0 : B.X) (h : Won (tens A B)) : Won A ∧ Won B :=
  match h with
  | ⟨p, hp⟩ => ⟨⟨p.1, fun x => (hp (x, y0)).1⟩, ⟨p.2, fun y => (hp (x0, y)).2⟩⟩

theorem won_unit : Won unit.{u} := ⟨PUnit.unit, fun _ => trivial⟩

/-- the linear implication game is won exactly by the strategies -/
theorem won_lolli (A B : Obj.{u}) : Won (lolli A B) ↔ Nonempty (H A B) :=
  ⟨fun ⟨g, hg⟩ => ⟨⟨g.1, g.2, fun u y => hg (u, y)⟩⟩,
   fun ⟨s⟩ => ⟨(s.f, s.F), fun p => s.cond p.1 p.2⟩⟩

theorem won_wth (A B : Obj.{u}) : Won (wth A B) ↔ Won A ∧ Won B :=
  ⟨fun ⟨p, hp⟩ => ⟨⟨p.1, fun x => hp (.inl x)⟩, ⟨p.2, fun y => hp (.inr y)⟩⟩,
   fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => ⟨(u, v), fun x => match x with
     | .inl a => hu a
     | .inr b => hv b⟩⟩

/-- !A is won iff A is (finite lists of counter-moves are answered one by one) -/
theorem all_of {X : Type u} {p : X → Prop} (h : ∀ x, p x) : (l : List X) → All p l
  | [] => trivial
  | x :: l => ⟨h x, all_of h l⟩

theorem won_bang (A : Obj.{u}) : Won (bang A) ↔ Won A :=
  ⟨fun h => strategy_wins (counit A) h,
   fun ⟨u, hu⟩ => ⟨u, fun φ => all_of hu (φ u)⟩⟩

end GameLL

end Found

#print axioms Found.GameLL.strategy_wins
#print axioms Found.GameLL.comp_wins
#print axioms Found.GameLL.won_tens
#print axioms Found.GameLL.won_tens_inv
#print axioms Found.GameLL.won_unit
#print axioms Found.GameLL.won_lolli
#print axioms Found.GameLL.won_wth
#print axioms Found.GameLL.won_bang
#print axioms Found.GameLL.all_of

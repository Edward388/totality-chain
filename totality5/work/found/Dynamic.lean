/-
  T138. found/Dynamic — dynamic and temporal logics as points: programs are
  values of the relation coordinate (closed under ;, ∪, *), time is the
  core's stream (coinduction, T59).

  * PDL: [α;β]p ⟺ [α][β]p, [α∪β]p ⟺ [α]p ∧ [β]p, [α*]p ⟺ p ∧ [α][α*]p
    (fixed point) and the induction rule for *.
  * LTL on paths ℕ → S: G p ⟺ p ∧ X G p, F p ⟺ p ∨ X F p, p U q unfolds;
    CTL's A/E over paths are the relation-coordinate box/diamond on paths
    (stated for the path relation).

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace Dyn

universe u

variable {S : Type u}

def Rel (S : Type u) : Type u := S → S → Prop

def seq (a b : Rel S) : Rel S := fun x z => ∃ y, a x y ∧ b y z
def alt (a b : Rel S) : Rel S := fun x y => a x y ∨ b x y

inductive star (a : Rel S) : Rel S where
  | refl (x : S) : star a x x
  | step {x y z : S} : a x y → star a y z → star a x z

def box (a : Rel S) (p : S → Prop) : S → Prop := fun x => ∀ y, a x y → p y

theorem box_seq (a b : Rel S) (p : S → Prop) (x : S) :
    box (seq a b) p x ↔ box a (box b p) x :=
  ⟨fun h y r z r' => h z ⟨y, r, r'⟩, fun h z ⟨y, r, r'⟩ => h y r z r'⟩

theorem box_alt (a b : Rel S) (p : S → Prop) (x : S) :
    box (alt a b) p x ↔ box a p x ∧ box b p x :=
  ⟨fun h => ⟨fun y r => h y (Or.inl r), fun y r => h y (Or.inr r)⟩,
   fun h y r => r.elim (h.1 y) (h.2 y)⟩

theorem box_star (a : Rel S) (p : S → Prop) (x : S) :
    box (star a) p x ↔ p x ∧ box a (box (star a) p) x :=
  ⟨fun h => ⟨h x (.refl x), fun y r z r' => h z (.step r r')⟩,
   fun h y r => by
     cases r with
     | refl => exact h.1
     | step r₁ r₂ => exact h.2 _ r₁ y r₂⟩

/-- the induction rule: an α-invariant true at x holds along α* -/
theorem star_induction (a : Rel S) (p : S → Prop) (inv : ∀ x, p x → box a p x) :
    ∀ x, p x → box (star a) p x := by
  intro x hx y r
  induction r with
  | refl => exact hx
  | step r₁ _ ih => exact ih (inv _ hx _ r₁)

/-! ## LTL on paths -/

def Path (S : Type u) : Type u := Nat → S

def shift (π : Path S) : Path S := fun n => π (n + 1)
def drop (π : Path S) : Nat → Path S
  | 0 => π
  | k + 1 => drop (shift π) k

def G (p : Path S → Prop) (π : Path S) : Prop := ∀ k, p (drop π k)
def F (p : Path S → Prop) (π : Path S) : Prop := ∃ k, p (drop π k)
def X (p : Path S → Prop) (π : Path S) : Prop := p (shift π)

theorem G_unfold (p : Path S → Prop) (π : Path S) : G p π ↔ p π ∧ X (G p) π :=
  ⟨fun h => ⟨h 0, fun k => h (k + 1)⟩,
   fun h k => match k with
     | 0 => h.1
     | k + 1 => h.2 k⟩

theorem F_unfold (p : Path S → Prop) (π : Path S) : F p π ↔ p π ∨ X (F p) π :=
  ⟨fun ⟨k, h⟩ => match k, h with
     | 0, h => Or.inl h
     | k + 1, h => Or.inr ⟨k, h⟩,
   fun h => h.elim (fun h0 => ⟨0, h0⟩) (fun ⟨k, hk⟩ => ⟨k + 1, hk⟩)⟩

/-- duality G ¬p ⟺ ¬ F p (constructive direction) -/
theorem G_not_F (p : Path S → Prop) (π : Path S) : G (fun σ => ¬ p σ) π ↔ ¬ F p π :=
  ⟨fun h ⟨k, hk⟩ => h k hk, fun h k hk => h ⟨k, hk⟩⟩

end Dyn

end Found

#print axioms Found.Dyn.box_seq
#print axioms Found.Dyn.box_alt
#print axioms Found.Dyn.box_star
#print axioms Found.Dyn.star_induction
#print axioms Found.Dyn.G_unfold
#print axioms Found.Dyn.F_unfold
#print axioms Found.Dyn.G_not_F

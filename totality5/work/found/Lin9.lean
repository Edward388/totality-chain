/-
  T190 (Lindström), part 9. found/Lin9 — inside C_n, the substructure on
  the A-elements with the copied symbols is isomorphic to (A, RA), and the
  one on the B-elements to (B, RB); isomorphisms can be inverted.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin8

namespace Found

namespace Lind

open FO FOCT NBGc

theorem lmap_comp {X Y Z : Type} (f : X → Y) (g : Y → Z) : (l : List X) → lmap g (lmap f l) = lmap (fun x => g (f x)) l
  | [] => rfl
  | x :: l => congrArg (List.cons (g (f x))) (lmap_comp f g l)

theorem lmap_id {X : Type} (f : X → X) (hf : ∀ x, f x = x) : (l : List X) → lmap f l = l
  | [] => rfl
  | x :: l => by show f x :: lmap f l = x :: l; rw [hf x, lmap_id f hf l]

/-- inverse isomorphism -/
def Iso.symm' {A B : Type} {RA : Nat → List A → Prop} {RB : Nat → List B → Prop} (i : Iso RA RB) : Iso RB RA where
  f := i.g
  g := i.f
  gf := i.fg
  fg := i.gf
  pres := fun r l => by
    have h := i.pres r (lmap i.g l)
    rw [lmap_comp, lmap_id _ i.fg] at h
    exact h.symm

section P

variable {A B : Type} (RA : Nat → List A → Prop) (RB : Nat → List B → Prop) (τ : List (Nat × Nat))
  (n : Nat) (v : Nat → A) (w : Nat → B)

def gA : CU A B → A
  | .a x => x
  | .b _ => v 0
  | .lv _ => v 0
  | .cd _ _ => v 0

def gB : CU A B → B
  | .a _ => w 0
  | .b y => y
  | .lv _ => w 0
  | .cd _ _ => w 0

/-- the A-part of C_n -/
def isoA : Iso RA (fun r l => Rsub (Rc RA RB τ n v w) 1 (cA r) l) where
  f := fun x => ⟨CU.a x, x, rfl⟩
  g := fun z => gA v z.val
  gf := fun _ => rfl
  fg := fun z => match z with
    | ⟨z0, x, e⟩ => by
      have h : z0 = CU.a x := inj1 e
      subst h
      rfl
  pres := fun r l => by
    show RA r l ↔ Rc RA RB τ n v w (cA r) (lmap Subtype.val (lmap (fun x => (⟨CU.a x, x, rfl⟩ : {z : CU A B // Rc RA RB τ n v w 1 [z]})) l))
    rw [lmap_comp]
    exact (rcA RA RB τ n v w r l).symm

/-- the B-part of C_n -/
def isoB : Iso RB (fun r l => Rsub (Rc RA RB τ n v w) 2 (cB r) l) where
  f := fun y => ⟨CU.b y, y, rfl⟩
  g := fun z => gB w z.val
  gf := fun _ => rfl
  fg := fun z => match z with
    | ⟨z0, y, e⟩ => by
      have h : z0 = CU.b y := inj1 e
      subst h
      rfl
  pres := fun r l => by
    show RB r l ↔ Rc RA RB τ n v w (cB r) (lmap Subtype.val (lmap (fun y => (⟨CU.b y, y, rfl⟩ : {z : CU A B // Rc RA RB τ n v w 2 [z]})) l))
    rw [lmap_comp]
    exact (rcB RA RB τ n v w r l).symm

end P

end Lind

end Found

#print axioms Found.Lind.Iso.symm'
#print axioms Found.Lind.isoA
#print axioms Found.Lind.isoB
#print axioms Found.Lind.lmap_comp
#print axioms Found.Lind.lmap_id

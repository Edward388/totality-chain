/-
  ym/Planar — T45, cycle 9 (exact 2D ℤ₂ case, towards the area law at every β).

  Plaquettes of the half-plane grid are pairs (x, y), x, y ∈ ℕ; a plaquette set is s : ℕ → ℕ → Bool.
  The vertical edge on the left of plaquette (x, y) belongs to (x−1, y) and (x, y); its parity is
      vpar s 0 y = s 0 y,   vpar s (x+1) y = s x y xor s (x+1) y.
    vpar_determines   two plaquette sets with the same vertical-edge parities are equal
    closed_empty      a plaquette set with every vertical edge even (a closed surface mod 2) is empty
  With LinkIntegral (only sets whose edges are all even survive) and Polymer (the expansion), the
  polymers contributing to a Wilson loop C on the half-plane are exactly the sets with boundary C,
  and there is at most one: the interior. This is the uniqueness step of ⟨W(C)⟩ = tanh(β)^Area.

  Lean 4 core only, proofs by hand, no axioms.
-/

namespace Planar

def bxor : Bool → Bool → Bool
  | true, b => !b
  | false, b => b

theorem bxor_cancel_left (a b c : Bool) (h : bxor a b = bxor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd h (fun h' => Bool.noConfusion h')

def vpar (s : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, y => s 0 y
  | x + 1, y => bxor (s x y) (s (x + 1) y)

/-- **A plaquette set is determined by its vertical-edge parities.** -/
theorem vpar_determines (s t : Nat → Nat → Bool) (h : ∀ x y, vpar s x y = vpar t x y) :
    ∀ x y, s x y = t x y := by
  intro x
  induction x with
  | zero => exact fun y => h 0 y
  | succ x ih =>
    intro y
    have e : bxor (s x y) (s (x + 1) y) = bxor (t x y) (t (x + 1) y) := h (x + 1) y
    rw [ih y] at e
    exact bxor_cancel_left _ _ _ e

/-- **Closed plaquette sets on the half-plane are empty.** -/
theorem closed_empty (s : Nat → Nat → Bool) (h : ∀ x y, vpar s x y = false) : ∀ x y, s x y = false :=
  vpar_determines s (fun _ _ => false) (fun x y => by
    rw [h x y]
    cases x with
    | zero => rfl
    | succ x => rfl)

/-! ## Axial gauge: plaquette variables are free coordinates -/

/-- Plaquette field of a vertical-link field in axial gauge (horizontal links trivial). -/
def plaq (v : Nat → Nat → Bool) (x y : Nat) : Bool := bxor (v x y) (v (x + 1) y)

/-- Rebuild the vertical links from the first column and the plaquettes. -/
def links (c : Nat → Bool) (p : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, y => c y
  | x + 1, y => bxor (p x y) (links c p x y)

theorem bxor_comm (a b : Bool) : bxor a b = bxor b a := by cases a <;> cases b <;> rfl

theorem bxor_self_left (a b : Bool) : bxor a (bxor a b) = b := by cases a <;> cases b <;> rfl

/-- **Every plaquette field is realised** (existence). -/
theorem plaq_links (c : Nat → Bool) (p : Nat → Nat → Bool) (x y : Nat) : plaq (links c p) x y = p x y := by
  show bxor (links c p x y) (bxor (p x y) (links c p x y)) = p x y
  rw [bxor_comm (p x y), bxor_self_left]

/-- **…by exactly one link field with the given first column** (uniqueness). -/
theorem links_unique (c : Nat → Bool) (v : Nat → Nat → Bool) (hc : ∀ y, v 0 y = c y) :
    ∀ x y, v x y = links c (plaq v) x y := by
  intro x
  induction x with
  | zero => exact hc
  | succ x ih =>
    intro y
    show v (x + 1) y = bxor (bxor (v x y) (v (x + 1) y)) (links c (plaq v) x y)
    rw [← ih y, bxor_comm (v x y), bxor_assoc, bxor_self_left']
where
  bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
    cases a <;> cases b <;> cases c <;> rfl
  bxor_self_left' (a b : Bool) : bxor a (bxor b b) = a := by cases a <;> cases b <;> rfl

end Planar

#print axioms Planar.bxor_cancel_left
#print axioms Planar.vpar_determines
#print axioms Planar.closed_empty
#print axioms Planar.bxor_comm
#print axioms Planar.bxor_self_left
#print axioms Planar.plaq_links
#print axioms Planar.links_unique

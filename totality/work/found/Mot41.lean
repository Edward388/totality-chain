/-
  T333 piece Mot41. found/Mot41 -- negating a correspondence cycle negates its numerical
  compositions (ring of correspondences: additive inverses).

  The negative of a correspondence cycle swaps the positive and negative multiplicity of every
  component (negC). Swapping commutes with the products and sums of (positive, negative) pairs
  (pmul_swap, padd_swap), so the numerical composition of negC G' with G against any test is the
  swapped pair (compRow_neg, compC_neg): -(G o G') = (-G') o G numerically. With Mot40 the
  composition G' ++ negC G' has a balanced pair (a, a) (compC_cancel), i.e. number 0.
    * swap, negC; pmul_swap, padd_swap, compRow_neg, compC_neg, compC_cancel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot40

namespace Found.Mot41

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot39 (pmul padd CorrC CompRow CompC)
open Found.Mot40 (compC_app)

def swap (x : Nat × Nat) : Nat × Nat := (x.2, x.1)

theorem pmul_swap (x y : Nat × Nat) : pmul (swap x) y = swap (pmul x y) := by
  show (x.2 * y.1 + x.1 * y.2, x.2 * y.2 + x.1 * y.1) = (x.1 * y.2 + x.2 * y.1, x.1 * y.1 + x.2 * y.2)
  rw [Nat.add_comm (x.2 * y.1), Nat.add_comm (x.2 * y.2)]

theorem padd_swap (x y : Nat × Nat) : padd (swap x) (swap y) = swap (padd x y) := rfl

section
variable {R : Type} (F : Fld R)

def negC {X Y : PVar F.toCRing} (G : CorrC F X Y) : CorrC F X Y := G.map (fun c => (swap c.1, c.2))

theorem compRow_neg (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) : forall (G : CorrC F Y Z) (n : Nat × Nat),
    CompRow F X Y Z c' W j pts G n -> CompRow F X Y Z (swap c'.1, c'.2) W j pts G (swap n)
  | [], n, h => by
    have e : n = (0, 0) := h
    rw [e]
    rfl
  | c :: G, _, h => by
    have ⟨k, r, hk, hr, e⟩ := h
    rw [e]
    refine Exists.intro k (Exists.intro (swap r) (And.intro hk (And.intro (compRow_neg X Y Z c' W j pts G r hr) ?_)))
    show swap (padd (pmul (pmul c'.1 c.1) (k, 0)) r) = padd (pmul (pmul (swap c'.1) c.1) (k, 0)) (swap r)
    rw [pmul_swap, pmul_swap, padd_swap]

theorem compC_neg (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G' : CorrC F X Y) (n : Nat × Nat),
    CompC F X Y Z G W j pts G' n -> CompC F X Y Z G W j pts (negC F G') (swap n)
  | [], n, h => by
    have e : n = (0, 0) := h
    rw [e]
    rfl
  | c' :: G', _, h => by
    have ⟨a, r, ha, hr, e⟩ := h
    rw [e]
    exact Exists.intro (swap a) (Exists.intro (swap r)
      (And.intro (compRow_neg F X Y Z c' W j pts G a ha) (And.intro (compC_neg X Y Z G W j pts G' r hr) rfl)))

/-- G' and its negative together compose to a balanced pair: number 0. -/
theorem compC_cancel (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) (G' : CorrC F X Y) (n : Nat × Nat) (h : CompC F X Y Z G W j pts G' n) :
    Exists fun a : Nat => CompC F X Y Z G W j pts (G' ++ negC F G') (a, a) := by
  refine Exists.intro (n.1 + n.2) ?_
  have t := compC_app F X Y Z G W j pts G' (negC F G') n (swap n) h (compC_neg F X Y Z G W j pts G' n h)
  have e : padd n (swap n) = (n.1 + n.2, n.1 + n.2) := by
    show (n.1 + n.2, n.2 + n.1) = (n.1 + n.2, n.1 + n.2)
    rw [Nat.add_comm n.2 n.1]
  rw [e] at t
  exact t

end

end Found.Mot41

#print axioms Found.Mot41.pmul_swap
#print axioms Found.Mot41.padd_swap
#print axioms Found.Mot41.compRow_neg
#print axioms Found.Mot41.compC_neg
#print axioms Found.Mot41.compC_cancel

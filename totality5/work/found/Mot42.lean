/-
  T333 piece Mot42. found/Mot42 -- negation in the second argument, and existence of the numerical
  composition of correspondence cycles (ring of correspondences).

  Negating the second correspondence cycle also swaps the numerical composition
  (compRow_neg_r, compC_neg_r): G' o (-G) = -(G' o G) numerically. When every pair of components
  has an intersection number in the chart (CompNum), the numerical composition of the cycles
  exists (compRow_exists, compC_exists); with Mot39 it is then a function of the two cycles and the
  test.
    * pmul_swap_r, compRow_neg_r, compC_neg_r, compRow_exists, compC_exists.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot41

namespace Found.Mot42

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot35 (CompNum)
open Found.Mot39 (pmul padd CorrC CompRow CompC)
open Found.Mot41 (swap negC pmul_swap padd_swap)

theorem pmul_swap_r (x y : Nat × Nat) : pmul x (swap y) = swap (pmul x y) := by
  show (x.1 * y.2 + x.2 * y.1, x.1 * y.1 + x.2 * y.2) = (x.1 * y.2 + x.2 * y.1, x.1 * y.1 + x.2 * y.2)
  rfl

section
variable {R : Type} (F : Fld R)

theorem compRow_neg_r (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) : forall (G : CorrC F Y Z) (n : Nat × Nat),
    CompRow F X Y Z c' W j pts G n -> CompRow F X Y Z c' W j pts (negC F G) (swap n)
  | [], n, h => by
    have e : n = (0, 0) := h
    rw [e]
    rfl
  | c :: G, _, h => by
    have ⟨k, r, hk, hr, e⟩ := h
    rw [e]
    refine Exists.intro k (Exists.intro (swap r) (And.intro hk (And.intro (compRow_neg_r X Y Z c' W j pts G r hr) ?_)))
    show swap (padd (pmul (pmul c'.1 c.1) (k, 0)) r) = padd (pmul (pmul c'.1 (swap c.1)) (k, 0)) (swap r)
    rw [pmul_swap_r, pmul_swap, padd_swap]

theorem compC_neg_r (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G' : CorrC F X Y) (n : Nat × Nat),
    CompC F X Y Z G W j pts G' n -> CompC F X Y Z (negC F G) W j pts G' (swap n)
  | [], n, h => by
    have e : n = (0, 0) := h
    rw [e]
    rfl
  | c' :: G', _, h => by
    have ⟨a, r, ha, hr, e⟩ := h
    rw [e]
    exact Exists.intro (swap a) (Exists.intro (swap r)
      (And.intro (compRow_neg_r F X Y Z c' W j pts G a ha) (And.intro (compC_neg_r X Y Z G W j pts G' r hr) rfl)))

theorem compRow_exists (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) : forall G : CorrC F Y Z,
    (forall c, c ∈ G -> Exists fun k => CompNum F X Y Z c'.2 c.2 W j pts k) ->
    Exists fun n => CompRow F X Y Z c' W j pts G n
  | [], _ => Exists.intro (0, 0) rfl
  | c :: G, h => by
    have ⟨k, hk⟩ := h c (List.Mem.head _)
    have ⟨r, hr⟩ := compRow_exists X Y Z c' W j pts G (fun c2 hc2 => h c2 (List.Mem.tail _ hc2))
    exact Exists.intro _ (Exists.intro k (Exists.intro r (And.intro hk (And.intro hr rfl))))

theorem compC_exists (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall G' : CorrC F X Y,
    (forall c', c' ∈ G' -> forall c, c ∈ G -> Exists fun k => CompNum F X Y Z c'.2 c.2 W j pts k) ->
    Exists fun n => CompC F X Y Z G W j pts G' n
  | [], _ => Exists.intro (0, 0) rfl
  | c' :: G', h => by
    have ⟨a, ha⟩ := compRow_exists F X Y Z c' W j pts G (h c' (List.Mem.head _))
    have ⟨r, hr⟩ := compC_exists X Y Z G W j pts G' (fun c2 hc2 => h c2 (List.Mem.tail _ hc2))
    exact Exists.intro _ (Exists.intro a (Exists.intro r (And.intro ha (And.intro hr rfl))))

end

end Found.Mot42

#print axioms Found.Mot42.pmul_swap_r
#print axioms Found.Mot42.compRow_neg_r
#print axioms Found.Mot42.compC_neg_r
#print axioms Found.Mot42.compRow_exists
#print axioms Found.Mot42.compC_exists

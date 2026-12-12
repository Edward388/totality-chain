/-
  T333 piece Mot39. found/Mot39 -- correspondences as integer combinations and their numerical
  composition (definition ladder toward the standard conjectures: the ring of correspondences).

  A correspondence cycle from X to Y is a list of closed subvarieties of X x Y, each with a
  positive and a negative multiplicity (CorrC, as Mot30 Cyc). The numerical composition of G'
  (from X to Y) and G (from Y to Z) against a test W on X x Z, read in the chart j through the
  points pts, is the sum over pairs of components of (multiplicity product) x CompNum,
  with signs kept as (positive, negative) pairs (pmul, CompRow, CompC). It is unique (compRow_unique,
  compC_unique), so the composed cycle has one numerical class per test.
    * CorrC, pmul, padd, CompRow, CompC; compRow_unique, compC_unique.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot38

namespace Found.Mot39

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot35 (CompNum compNum_unique)

/-- (a - b)(c - d) = (ac + bd) - (ad + bc). -/
def pmul (x y : Nat × Nat) : Nat × Nat := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def padd (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)

section
variable {R : Type} (F : Fld R)

/-- A correspondence cycle from X to Y. -/
abbrev CorrC (X Y : PVar F.toCRing) := List ((Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))

/-- One component c' of G' composed with all of G, against W. -/
def CompRow (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) : CorrC F Y Z -> Nat × Nat -> Prop
  | [], n => n = (0, 0)
  | c :: G, n => Exists fun k : Nat => Exists fun r : Nat × Nat =>
      CompNum F X Y Z c'.2 c.2 W j pts k /\ CompRow X Y Z c' W j pts G r /\ n = padd (pmul (pmul c'.1 c.1) (k, 0)) r

/-- The numerical composition (G o G') . W of two correspondence cycles. -/
def CompC (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : CorrC F X Y -> Nat × Nat -> Prop
  | [], n => n = (0, 0)
  | c' :: G', n => Exists fun a : Nat × Nat => Exists fun r : Nat × Nat =>
      CompRow F X Y Z c' W j pts G a /\ CompC X Y Z G W j pts G' r /\ n = padd a r

theorem compRow_unique (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) :
    forall (G : CorrC F Y Z) (n n' : Nat × Nat), CompRow F X Y Z c' W j pts G n -> CompRow F X Y Z c' W j pts G n' -> n = n'
  | [], _, _, h, h' => h.trans h'.symm
  | c :: G, _, _, h, h' => by
    have ⟨k, r, hk, hr, e⟩ := h
    have ⟨k', r', hk', hr', e'⟩ := h'
    rw [e, e', compNum_unique F X Y Z c'.2 c.2 W j pts k k' hk hk', compRow_unique X Y Z c' W j pts G r r' hr hr']

theorem compC_unique (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G' : CorrC F X Y) (n n' : Nat × Nat),
    CompC F X Y Z G W j pts G' n -> CompC F X Y Z G W j pts G' n' -> n = n'
  | [], _, _, h, h' => h.trans h'.symm
  | c' :: G', _, _, h, h' => by
    have ⟨a, r, ha, hr, e⟩ := h
    have ⟨a', r', ha', hr', e'⟩ := h'
    rw [e, e', compRow_unique F X Y Z c' W j pts G a a' ha ha', compC_unique X Y Z G W j pts G' r r' hr hr']

end

end Found.Mot39

#print axioms Found.Mot39.compRow_unique
#print axioms Found.Mot39.compC_unique

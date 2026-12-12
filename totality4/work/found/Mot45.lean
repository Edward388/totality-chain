/-
  T333 piece Mot45. found/Mot45 -- the action of the negative of a correspondence, and
  numerical equivalence of negatives (definition ladder toward numerical motives).

  The action of negC G on cycles is the swapped pair of the action of G (actC_neg); since swapping
  twice is the identity (swap_swap, negC_negC), numerically equivalent correspondences have
  numerically equivalent negatives (actEq_neg). Mot44 ActEq compares the (positive, negative)
  pairs themselves; the equivalence of the numbers they stand for compares differences
  (ActEqD: n1.1 + n2.2 = n2.1 + n1.2 whenever both actions exist). Under it G ++ negC G is
  equivalent to the empty correspondence (actEqD_cancel).
    * ActEqD; app_split, swap_swap, negC_negC, actC_neg, actC_neg_iff, actEq_neg, actEqD_cancel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot44

namespace Found.Mot45

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot39 (pmul padd CorrC)
open Found.Mot41 (swap negC pmul_swap padd_swap)
open Found.Mot43 (ActC)
open Found.Mot44 (ActEq)

theorem swap_swap (x : Nat × Nat) : swap (swap x) = x := rfl

section
variable {R : Type} (F : Fld R)

theorem negC_negC {X Y : PVar F.toCRing} : forall G : CorrC F X Y, negC F (negC F G) = G
  | [] => rfl
  | c :: G => congrArg (List.cons c) (negC_negC G)

theorem actC_neg (X Y : PVar F.toCRing) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) :
    forall (G : CorrC F X Y) (n : Nat × Nat), ActC F X Y Z W j pts G n -> ActC F X Y Z W j pts (negC F G) (swap n)
  | [], n, h => by
    have e : n = (0, 0) := h
    rw [e]
    rfl
  | c :: G, _, h => by
    have ⟨k, r, hk, hr, e⟩ := h
    rw [e]
    refine Exists.intro k (Exists.intro (swap r) (And.intro hk (And.intro (actC_neg X Y Z W j pts G r hr) ?_)))
    show swap (padd (pmul c.1 (k, 0)) r) = padd (pmul (swap c.1) (k, 0)) (swap r)
    rw [pmul_swap, padd_swap]

theorem actC_neg_iff (X Y : PVar F.toCRing) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R))
    (G : CorrC F X Y) (n : Nat × Nat) : ActC F X Y Z W j pts (negC F G) n <-> ActC F X Y Z W j pts G (swap n) := by
  apply Iff.intro
  · intro h
    have t := actC_neg F X Y Z W j pts (negC F G) n h
    rw [negC_negC] at t
    exact t
  · intro h
    exact actC_neg F X Y Z W j pts G (swap n) h

theorem actEq_neg (X Y : PVar F.toCRing) (G1 G2 : CorrC F X Y) (h : ActEq F X Y G1 G2) :
    ActEq F X Y (negC F G1) (negC F G2) :=
  fun Z W j pts n => (actC_neg_iff F X Y Z W j pts G1 n).trans
    ((h Z W j pts (swap n)).trans (actC_neg_iff F X Y Z W j pts G2 n).symm)

/-- An action of G1 ++ G2 restricts to actions of G1 and of G2. -/
theorem app_split (X Y : PVar F.toCRing) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) :
    forall (G1 G2 : CorrC F X Y) (n : Nat × Nat), ActC F X Y Z W j pts (G1 ++ G2) n ->
      (Exists fun a => ActC F X Y Z W j pts G1 a) /\ (Exists fun b => ActC F X Y Z W j pts G2 b)
  | [], _, n, h => And.intro (Exists.intro (0, 0) rfl) (Exists.intro n h)
  | c :: G1, G2, _, h => by
    have ⟨k, r, hk, hr, _⟩ := h
    have ⟨⟨a, ha⟩, hb⟩ := app_split X Y Z W j pts G1 G2 r hr
    exact And.intro (Exists.intro _ (Exists.intro k (Exists.intro a (And.intro hk (And.intro ha rfl))))) hb

/-- The same numbers (as differences) wherever both actions exist. -/
def ActEqD (X Y : PVar F.toCRing) (G1 G2 : CorrC F X Y) : Prop :=
  forall (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) (n1 n2 : Nat × Nat),
    ActC F X Y Z W j pts G1 n1 -> ActC F X Y Z W j pts G2 n2 -> n1.1 + n2.2 = n2.1 + n1.2

/-- G ++ negC G acts as 0. -/
theorem actEqD_cancel (X Y : PVar F.toCRing) (G : CorrC F X Y) : ActEqD F X Y (G ++ negC F G) [] := by
  intro Z W j pts n1 n2 h1 h2
  have e2 : n2 = (0, 0) := h2
  rw [e2]
  have ⟨m, hm⟩ : Exists fun m => ActC F X Y Z W j pts G m := by
    exact (app_split F X Y Z W j pts G (negC F G) n1 h1).1
  have s := Found.Mot43.actC_app F X Y Z W j pts G (negC F G) m (swap m) hm (actC_neg F X Y Z W j pts G m hm)
  have e := Found.Mot43.actC_unique F X Y Z W j pts _ n1 _ h1 s
  rw [e]
  show m.1 + m.2 + 0 = 0 + (m.2 + m.1)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm m.2 m.1]

end

end Found.Mot45

#print axioms Found.Mot45.swap_swap
#print axioms Found.Mot45.negC_negC
#print axioms Found.Mot45.actC_neg
#print axioms Found.Mot45.actC_neg_iff
#print axioms Found.Mot45.actEq_neg
#print axioms Found.Mot45.app_split
#print axioms Found.Mot45.actEqD_cancel

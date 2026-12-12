/-
  T333 piece Mot43. found/Mot43 -- the action of a correspondence on cycles, numerically
  (definition ladder toward the standard conjectures: G_* on algebraic cycles).

  A correspondence G from X to Y sends a cycle Z on X to G_* Z = p2_* (G . p1^* Z) on Y. By the
  projection formula its intersection number with a test W on Y is that of G . p1^* Z with
  p2^* W on X x Y (ActNum: Mot35 ProjNum of meet G (pull1 Z) against pull2 W), defined without a
  pushforward and unique (actNum_unique). For a correspondence cycle the numbers add over its
  components with their multiplicities (ActC, actC_unique, actC_app).
    * ActNum, ActC; actNum_unique, actC_unique, actC_app.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot42

namespace Found.Mot43

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot33 (pull1 pull2 meet)
open Found.Mot35 (ProjNum projNum_unique)
open Found.Mot39 (pmul padd CorrC)
open Found.Mot40 (padd_assoc zero_padd)

section
variable {R : Type} (F : Fld R)

/-- (G_* Z) . W = (G . p1^* Z) . p2^* W, in the chart j through pts. -/
def ActNum (X Y : PVar F.toCRing) (G : Sub F.toCRing (prodV F.toCRing X Y)) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y)
    (j : Nat) (pts : List (List R)) (n : Nat) : Prop :=
  ProjNum F (V := prodV F.toCRing X Y) j (meet F.toCRing G (pull1 F.toCRing X Y Z)) (pull2 F.toCRing X Y W) pts n

theorem actNum_unique (X Y : PVar F.toCRing) (G : Sub F.toCRing (prodV F.toCRing X Y)) (Z : Sub F.toCRing X)
    (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) (n n' : Nat)
    (h : ActNum F X Y G Z W j pts n) (h' : ActNum F X Y G Z W j pts n') : n = n' :=
  projNum_unique F j _ _ pts n n' h h'

/-- The action of a correspondence cycle: sum over components with multiplicities. -/
def ActC (X Y : PVar F.toCRing) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) :
    CorrC F X Y -> Nat × Nat -> Prop
  | [], n => n = (0, 0)
  | c :: G, n => Exists fun k : Nat => Exists fun r : Nat × Nat =>
      ActNum F X Y c.2 Z W j pts k /\ ActC X Y Z W j pts G r /\ n = padd (pmul c.1 (k, 0)) r

theorem actC_unique (X Y : PVar F.toCRing) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) :
    forall (G : CorrC F X Y) (n n' : Nat × Nat), ActC F X Y Z W j pts G n -> ActC F X Y Z W j pts G n' -> n = n'
  | [], _, _, h, h' => h.trans h'.symm
  | c :: G, _, _, h, h' => by
    have ⟨k, r, hk, hr, e⟩ := h
    have ⟨k', r', hk', hr', e'⟩ := h'
    rw [e, e', actNum_unique F X Y c.2 Z W j pts k k' hk hk', actC_unique X Y Z W j pts G r r' hr hr']

theorem actC_app (X Y : PVar F.toCRing) (Z : Sub F.toCRing X) (W : Sub F.toCRing Y) (j : Nat) (pts : List (List R)) :
    forall (G1 G2 : CorrC F X Y) (n1 n2 : Nat × Nat),
    ActC F X Y Z W j pts G1 n1 -> ActC F X Y Z W j pts G2 n2 -> ActC F X Y Z W j pts (G1 ++ G2) (padd n1 n2)
  | [], _, n1, n2, h1, h2 => by
    have e : n1 = (0, 0) := h1
    rw [e, zero_padd]
    exact h2
  | c :: G1, G2, _, n2, h1, h2 => by
    have ⟨k, r, hk, hr, e⟩ := h1
    rw [e, padd_assoc]
    exact Exists.intro k (Exists.intro (padd r n2) (And.intro hk (And.intro (actC_app X Y Z W j pts G1 G2 r n2 hr h2) rfl)))

end

end Found.Mot43

#print axioms Found.Mot43.actNum_unique
#print axioms Found.Mot43.actC_unique
#print axioms Found.Mot43.actC_app

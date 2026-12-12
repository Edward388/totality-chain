/-
  T333 piece Mot35. found/Mot35 -- intersection numbers of closed subvarieties of a projective
  variety in a chart, and the numerical composition of correspondences (definition ladder toward
  the standard conjectures).

  Two closed subvarieties S, T of a projective variety V meet away from the hyperplane x_j = 0
  when every nonzero common zero of their generators has a nonzero j-th coordinate (AwayFrom).
  Then their intersection number is the affine one (Mot30 IntNum) of the dehomogenized generators
  in the chart U_j (ProjNum), and it is unique (projNum_unique). For correspondences G' on X x Y,
  G on Y x Z and a test subvariety W of X x Z, the numerical composition (G o G') . W is the
  intersection number in the triple product of p12^* G' . p23^* G with p13^* W (CompNum, with Mot34
  tripleMeet's pieces), the projection formula form of p13_* (p12^* G' . p23^* G) . W; it is
  unique (compNum_unique). Two pairs of correspondences compose to numerically equal cycles when
  all these numbers agree (CompEq), an equivalence relation (compEq_refl, compEq_symm, compEq_trans).
    * nthR, AwayFrom, ProjNum, CompNum, CompEq;
    * projNum_unique, compNum_unique, compEq_refl, compEq_symm, compEq_trans.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot34

namespace Found.Mot35

open Found.Mot1 (Fld Pol)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot8 (dehom)
open Found.Mot9 (evalP)
open Found.Mot27 (AllL)
open Found.Mot30 (IntNum intNum_unique)
open Found.Mot33 (meet)
open Found.Mot34 (triple p12 p23 p13)

/-- The j-th entry of a list (z when missing). -/
def nthR {R : Type} (z : R) : Nat -> List R -> R
  | _, [] => z
  | 0, a :: _ => a
  | j + 1, _ :: l => nthR z j l

section
variable {R : Type} (F : Fld R)

/-- Every nonzero common zero of S and T has a nonzero j-th coordinate. -/
def AwayFrom {V : PVar F.toCRing} (j : Nat) (S T : Sub F.toCRing V) : Prop :=
  forall pt : List R, pt.length = V.n + 1 -> (Exists fun i => nthR F.zero i pt = F.zero -> False) ->
    AllL (fun g => evalP F.toCRing g pt = F.zero) (S.gens ++ T.gens) -> nthR F.zero j pt = F.zero -> False

/-- The intersection number of S and T, read in the chart U_j through the points pts. -/
def ProjNum {V : PVar F.toCRing} (j : Nat) (S T : Sub F.toCRing V) (pts : List (List R)) (n : Nat) : Prop :=
  AwayFrom F j S T /\ IntNum F (S.gens.map (dehom j)) (T.gens.map (dehom j)) V.n pts n

theorem projNum_unique {V : PVar F.toCRing} (j : Nat) (S T : Sub F.toCRing V) (pts : List (List R)) (n n' : Nat)
    (h : ProjNum F j S T pts n) (h' : ProjNum F j S T pts n') : n = n' :=
  intNum_unique F _ _ V.n pts n n' h.2 h'.2

/-- The numerical composition (G o G') . W = (p12^* G' . p23^* G) . p13^* W. -/
def CompNum (X Y Z : PVar F.toCRing) (G' : Sub F.toCRing (prodV F.toCRing X Y)) (G : Sub F.toCRing (prodV F.toCRing Y Z))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) (n : Nat) : Prop :=
  ProjNum F (V := triple F.toCRing X Y Z) j
    (meet F.toCRing (p12 F.toCRing X Y Z G') (p23 F.toCRing X Y Z G)) (p13 F.toCRing X Y Z W) pts n

theorem compNum_unique (X Y Z : PVar F.toCRing) (G' : Sub F.toCRing (prodV F.toCRing X Y))
    (G : Sub F.toCRing (prodV F.toCRing Y Z)) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) (n n' : Nat) (h : CompNum F X Y Z G' G W j pts n) (h' : CompNum F X Y Z G' G W j pts n') :
    n = n' :=
  projNum_unique F j _ _ pts n n' h h'

/-- Two composable pairs give numerically equal compositions. -/
def CompEq (X Y Y' Z : PVar F.toCRing) (G1' : Sub F.toCRing (prodV F.toCRing X Y)) (G1 : Sub F.toCRing (prodV F.toCRing Y Z))
    (G2' : Sub F.toCRing (prodV F.toCRing X Y')) (G2 : Sub F.toCRing (prodV F.toCRing Y' Z)) : Prop :=
  forall (W : Sub F.toCRing (prodV F.toCRing X Z)) (j j' : Nat) (pts pts' : List (List R)) (n : Nat),
    (Exists fun m => CompNum F X Y Z G1' G1 W j pts m) -> (Exists fun m => CompNum F X Y' Z G2' G2 W j' pts' m) ->
    (CompNum F X Y Z G1' G1 W j pts n <-> CompNum F X Y' Z G2' G2 W j' pts' n)

theorem compEq_refl (X Y Z : PVar F.toCRing) (G' : Sub F.toCRing (prodV F.toCRing X Y)) (G : Sub F.toCRing (prodV F.toCRing Y Z))
    (hj : forall W j j' pts pts' m m', CompNum F X Y Z G' G W j pts m -> CompNum F X Y Z G' G W j' pts' m' -> m = m') :
    CompEq F X Y Y Z G' G G' G :=
  fun W j j' pts pts' n h1 h2 => by
    have ⟨m1, h1⟩ := h1
    have ⟨m2, h2⟩ := h2
    have e := hj W j j' pts pts' m1 m2 h1 h2
    apply Iff.intro
    · intro h
      rw [compNum_unique F X Y Z G' G W j pts n m1 h h1, e]
      exact h2
    · intro h
      rw [compNum_unique F X Y Z G' G W j' pts' n m2 h h2, <- e]
      exact h1

theorem compEq_symm (X Y Y' Z : PVar F.toCRing) (G1' : Sub F.toCRing (prodV F.toCRing X Y))
    (G1 : Sub F.toCRing (prodV F.toCRing Y Z)) (G2' : Sub F.toCRing (prodV F.toCRing X Y'))
    (G2 : Sub F.toCRing (prodV F.toCRing Y' Z)) (h : CompEq F X Y Y' Z G1' G1 G2' G2) : CompEq F X Y' Y Z G2' G2 G1' G1 :=
  fun W j j' pts pts' n h1 h2 => (h W j' j pts' pts n h2 h1).symm

theorem compEq_trans (X Y1 Y2 Y3 Z : PVar F.toCRing) (A' : Sub F.toCRing (prodV F.toCRing X Y1))
    (A : Sub F.toCRing (prodV F.toCRing Y1 Z)) (B' : Sub F.toCRing (prodV F.toCRing X Y2))
    (B : Sub F.toCRing (prodV F.toCRing Y2 Z)) (C' : Sub F.toCRing (prodV F.toCRing X Y3))
    (C : Sub F.toCRing (prodV F.toCRing Y3 Z))
    (hB : forall W, Exists fun j => Exists fun pts => Exists fun m => CompNum F X Y2 Z B' B W j pts m)
    (h1 : CompEq F X Y1 Y2 Z A' A B' B) (h2 : CompEq F X Y2 Y3 Z B' B C' C) : CompEq F X Y1 Y3 Z A' A C' C :=
  fun W j j' pts pts' n ha hc => by
    have ⟨jb, ptsb, mb, hb⟩ := hB W
    have hb' : Exists fun m => CompNum F X Y2 Z B' B W jb ptsb m := Exists.intro mb hb
    exact (h1 W j jb pts ptsb n ha hb').trans (h2 W jb j' ptsb pts' n hb' hc)

end

end Found.Mot35

#print axioms Found.Mot35.projNum_unique
#print axioms Found.Mot35.compNum_unique
#print axioms Found.Mot35.compEq_refl
#print axioms Found.Mot35.compEq_symm
#print axioms Found.Mot35.compEq_trans

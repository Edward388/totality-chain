/-
  T333 piece Mot50. found/Mot50 -- the sum of two morphisms of numerical motives is a morphism
  (Hom groups of numerical motives are closed under addition).

  The intersection numbers of a correspondence cycle add under concatenation and split back
  (intCorr_app, intCorr_split); so do the numerical compositions in each argument (Mot40, and
  compRow_split, compC_split_r, compC_split_l here). Hence if f1 and f2 have the same numbers as
  their compositions with the projectors, so does f1 ++ f2 (sameNum_app_r, sameNum_app_l), and the
  sum of two morphisms (X, p) -> (Y, q) is a morphism (hom_app).
    * intCorr_app, intCorr_split, compRow_split, compC_split_r, compC_split_l, sameNum_app_r,
      sameNum_app_l, hom_app.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot49

namespace Found.Mot50

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot39 (padd CorrC CompRow CompC compC_unique)
open Found.Mot40 (padd_assoc zero_padd compC_app compC_app_r)
open Found.Mot46 (diff_add)
open Found.Mot48 (IntCorr intCorr_unique NumMot)
open Found.Mot49 (SameNum MotHom)

section
variable {R : Type} (F : Fld R)

theorem intCorr_app (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R)) :
    forall (G1 G2 : CorrC F X Y) (n1 n2 : Nat × Nat),
    IntCorr F X Y W j pts G1 n1 -> IntCorr F X Y W j pts G2 n2 -> IntCorr F X Y W j pts (G1 ++ G2) (padd n1 n2)
  | [], _, n1, n2, h1, h2 => by
    have e : n1 = (0, 0) := h1
    rw [e, zero_padd]
    exact h2
  | c :: G1, G2, _, n2, h1, h2 => by
    have ⟨k, r, hk, hr, e⟩ := h1
    rw [e, padd_assoc]
    exact Exists.intro k (Exists.intro (padd r n2) (And.intro hk (And.intro (intCorr_app X Y W j pts G1 G2 r n2 hr h2) rfl)))

theorem intCorr_split (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R)) :
    forall (G1 G2 : CorrC F X Y) (n : Nat × Nat), IntCorr F X Y W j pts (G1 ++ G2) n ->
      (Exists fun a => IntCorr F X Y W j pts G1 a) /\ (Exists fun b => IntCorr F X Y W j pts G2 b)
  | [], _, n, h => And.intro (Exists.intro (0, 0) rfl) (Exists.intro n h)
  | c :: G1, G2, _, h => by
    have ⟨k, r, hk, hr, _⟩ := h
    have ⟨⟨a, ha⟩, hb⟩ := intCorr_split X Y W j pts G1 G2 r hr
    exact And.intro (Exists.intro _ (Exists.intro k (Exists.intro a (And.intro hk (And.intro ha rfl))))) hb

theorem compRow_split (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) :
    forall (G1 G2 : CorrC F Y Z) (n : Nat × Nat), CompRow F X Y Z c' W j pts (G1 ++ G2) n ->
      (Exists fun a => CompRow F X Y Z c' W j pts G1 a) /\ (Exists fun b => CompRow F X Y Z c' W j pts G2 b)
  | [], _, n, h => And.intro (Exists.intro (0, 0) rfl) (Exists.intro n h)
  | c :: G1, G2, _, h => by
    have ⟨k, r, hk, hr, _⟩ := h
    have ⟨⟨a, ha⟩, hb⟩ := compRow_split X Y Z c' W j pts G1 G2 r hr
    exact And.intro (Exists.intro _ (Exists.intro k (Exists.intro a (And.intro hk (And.intro ha rfl))))) hb

theorem compC_split_r (X Y Z : PVar F.toCRing) (G1 G2 : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G' : CorrC F X Y) (n : Nat × Nat), CompC F X Y Z (G1 ++ G2) W j pts G' n ->
      (Exists fun a => CompC F X Y Z G1 W j pts G' a) /\ (Exists fun b => CompC F X Y Z G2 W j pts G' b)
  | [], _, _ => And.intro (Exists.intro (0, 0) rfl) (Exists.intro (0, 0) rfl)
  | c' :: G', _, h => by
    have ⟨a, r, ha, hr, _⟩ := h
    have ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := compRow_split F X Y Z c' W j pts G1 G2 a ha
    have ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩⟩ := compC_split_r X Y Z G1 G2 W j pts G' r hr
    exact And.intro (Exists.intro _ (Exists.intro a1 (Exists.intro r1 (And.intro ha1 (And.intro hr1 rfl)))))
      (Exists.intro _ (Exists.intro a2 (Exists.intro r2 (And.intro ha2 (And.intro hr2 rfl)))))

theorem compC_split_l (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G1 G2 : CorrC F X Y) (n : Nat × Nat), CompC F X Y Z G W j pts (G1 ++ G2) n ->
      (Exists fun a => CompC F X Y Z G W j pts G1 a) /\ (Exists fun b => CompC F X Y Z G W j pts G2 b)
  | [], _, n, h => And.intro (Exists.intro (0, 0) rfl) (Exists.intro n h)
  | c' :: G1, G2, _, h => by
    have ⟨a, r, ha, hr, _⟩ := h
    have ⟨⟨a1, ha1⟩, hb⟩ := compC_split_l X Y Z G W j pts G1 G2 r hr
    exact And.intro (Exists.intro _ (Exists.intro a (Exists.intro a1 (And.intro ha (And.intro ha1 rfl))))) hb

/-- Closed under ++ in the composed (second) argument and the compared correspondence. -/
theorem sameNum_app_r (X Y Z : PVar F.toCRing) (G' : CorrC F X Y) (G1 G2 : CorrC F Y Z) (f1 f2 : CorrC F X Z)
    (h1 : SameNum F X Y Z G' G1 f1) (h2 : SameNum F X Y Z G' G2 f2) : SameNum F X Y Z G' (G1 ++ G2) (f1 ++ f2) := by
  intro W j pts n m a b
  have ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := compC_split_r F X Y Z G1 G2 W j pts G' n a
  have ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := intCorr_split F X Z W j pts f1 f2 m b
  rw [compC_unique F X Y Z (G1 ++ G2) W j pts G' n _ a (compC_app_r F X Y Z G1 G2 W j pts G' a1 a2 ha1 ha2),
    intCorr_unique F X Z W j pts (f1 ++ f2) m _ b (intCorr_app F X Z W j pts f1 f2 b1 b2 hb1 hb2)]
  exact diff_add a1 a2 b1 b2 (h1 W j pts a1 b1 ha1 hb1) (h2 W j pts a2 b2 ha2 hb2)

/-- Closed under ++ in the first argument and the compared correspondence. -/
theorem sameNum_app_l (X Y Z : PVar F.toCRing) (G1' G2' : CorrC F X Y) (G : CorrC F Y Z) (f1 f2 : CorrC F X Z)
    (h1 : SameNum F X Y Z G1' G f1) (h2 : SameNum F X Y Z G2' G f2) : SameNum F X Y Z (G1' ++ G2') G (f1 ++ f2) := by
  intro W j pts n m a b
  have ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩ := compC_split_l F X Y Z G W j pts G1' G2' n a
  have ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩ := intCorr_split F X Z W j pts f1 f2 m b
  rw [compC_unique F X Y Z G W j pts (G1' ++ G2') n _ a (compC_app F X Y Z G W j pts G1' G2' a1 a2 ha1 ha2),
    intCorr_unique F X Z W j pts (f1 ++ f2) m _ b (intCorr_app F X Z W j pts f1 f2 b1 b2 hb1 hb2)]
  exact diff_add a1 a2 b1 b2 (h1 W j pts a1 b1 ha1 hb1) (h2 W j pts a2 b2 ha2 hb2)

/-- The sum of two morphisms of numerical motives is a morphism. -/
theorem hom_app (M N : NumMot F) (f1 f2 : CorrC F M.X N.X) (h1 : MotHom F M N f1) (h2 : MotHom F M N f2) :
    MotHom F M N (f1 ++ f2) :=
  And.intro (sameNum_app_r F M.X M.X N.X M.p f1 f2 f1 f2 h1.1 h2.1)
    (sameNum_app_l F M.X N.X N.X f1 f2 N.p f1 f2 h1.2 h2.2)

end

end Found.Mot50

#print axioms Found.Mot50.intCorr_app
#print axioms Found.Mot50.intCorr_split
#print axioms Found.Mot50.compRow_split
#print axioms Found.Mot50.compC_split_r
#print axioms Found.Mot50.compC_split_l
#print axioms Found.Mot50.sameNum_app_r
#print axioms Found.Mot50.sameNum_app_l
#print axioms Found.Mot50.hom_app

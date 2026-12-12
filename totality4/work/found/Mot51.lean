/-
  T333 piece Mot51. found/Mot51 -- the negative of a morphism of numerical motives is a morphism
  (Hom groups of numerical motives are closed under negation).

  The intersection numbers of negC G are the swapped numbers of G (intCorr_neg), and the numerical
  compositions with a negated argument are swapped (Mot41 compC_neg, Mot42 compC_neg_r; read back
  through negC (negC G) = G, compC_negr_iff, compC_negl_iff). So SameNum is preserved when the
  composed argument and the compared correspondence are both negated (sameNum_neg_r,
  sameNum_neg_l), and the negative of a morphism is a morphism (hom_neg).
    * intCorr_neg, intCorr_neg_iff, compC_negr_iff, compC_negl_iff, swap_diff, sameNum_neg_r,
      sameNum_neg_l, hom_neg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot50

namespace Found.Mot51

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot39 (pmul padd CorrC CompC)
open Found.Mot41 (swap negC pmul_swap padd_swap compC_neg)
open Found.Mot42 (compC_neg_r)
open Found.Mot45 (negC_negC)
open Found.Mot48 (IntCorr NumMot)
open Found.Mot49 (SameNum MotHom)

theorem swap_diff (n m : Nat × Nat) (h : (swap n).1 + (swap m).2 = (swap m).1 + (swap n).2) : n.1 + m.2 = m.1 + n.2 := by
  have t : n.2 + m.1 = m.2 + n.1 := h
  rw [Nat.add_comm n.1, Nat.add_comm m.1]
  exact t.symm

section
variable {R : Type} (F : Fld R)

theorem intCorr_neg (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R)) :
    forall (G : CorrC F X Y) (n : Nat × Nat), IntCorr F X Y W j pts G n -> IntCorr F X Y W j pts (negC F G) (swap n)
  | [], n, h => by
    have e : n = (0, 0) := h
    rw [e]
    rfl
  | c :: G, _, h => by
    have ⟨k, r, hk, hr, e⟩ := h
    rw [e]
    refine Exists.intro k (Exists.intro (swap r) (And.intro hk (And.intro (intCorr_neg X Y W j pts G r hr) ?_)))
    show swap (padd (pmul c.1 (k, 0)) r) = padd (pmul (swap c.1) (k, 0)) (swap r)
    rw [pmul_swap, padd_swap]

theorem intCorr_neg_iff (X Y : PVar F.toCRing) (W : Sub F.toCRing (prodV F.toCRing X Y)) (j : Nat) (pts : List (List R))
    (G : CorrC F X Y) (n : Nat × Nat) (h : IntCorr F X Y W j pts (negC F G) n) : IntCorr F X Y W j pts G (swap n) := by
  have t := intCorr_neg F X Y W j pts (negC F G) n h
  rw [negC_negC] at t
  exact t

theorem compC_negr_iff (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) (G' : CorrC F X Y) (n : Nat × Nat) (h : CompC F X Y Z (negC F G) W j pts G' n) :
    CompC F X Y Z G W j pts G' (swap n) := by
  have t := compC_neg_r F X Y Z (negC F G) W j pts G' n h
  rw [negC_negC] at t
  exact t

theorem compC_negl_iff (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) (G' : CorrC F X Y) (n : Nat × Nat) (h : CompC F X Y Z G W j pts (negC F G') n) :
    CompC F X Y Z G W j pts G' (swap n) := by
  have t := compC_neg F X Y Z G W j pts (negC F G') n h
  rw [negC_negC] at t
  exact t

theorem sameNum_neg_r (X Y Z : PVar F.toCRing) (G' : CorrC F X Y) (G : CorrC F Y Z) (f : CorrC F X Z)
    (h : SameNum F X Y Z G' G f) : SameNum F X Y Z G' (negC F G) (negC F f) :=
  fun W j pts n m a b => swap_diff n m (h W j pts (swap n) (swap m)
    (compC_negr_iff F X Y Z G W j pts G' n a) (intCorr_neg_iff F X Z W j pts f m b))

theorem sameNum_neg_l (X Y Z : PVar F.toCRing) (G' : CorrC F X Y) (G : CorrC F Y Z) (f : CorrC F X Z)
    (h : SameNum F X Y Z G' G f) : SameNum F X Y Z (negC F G') G (negC F f) :=
  fun W j pts n m a b => swap_diff n m (h W j pts (swap n) (swap m)
    (compC_negl_iff F X Y Z G W j pts G' n a) (intCorr_neg_iff F X Z W j pts f m b))

/-- The negative of a morphism of numerical motives is a morphism. -/
theorem hom_neg (M N : NumMot F) (f : CorrC F M.X N.X) (h : MotHom F M N f) : MotHom F M N (negC F f) :=
  And.intro (sameNum_neg_r F M.X M.X N.X M.p f f h.1) (sameNum_neg_l F M.X N.X N.X f N.p f h.2)

end

end Found.Mot51

#print axioms Found.Mot51.swap_diff
#print axioms Found.Mot51.intCorr_neg
#print axioms Found.Mot51.intCorr_neg_iff
#print axioms Found.Mot51.compC_negr_iff
#print axioms Found.Mot51.compC_negl_iff
#print axioms Found.Mot51.sameNum_neg_r
#print axioms Found.Mot51.sameNum_neg_l
#print axioms Found.Mot51.hom_neg

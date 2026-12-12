/-
  T333 piece Mot46. found/Mot46 -- the difference-based numerical equivalence of correspondences
  is an equivalence relation compatible with sums and negatives (toward Hom groups of numerical
  motives).

  ActEqD (Mot45) is reflexive (actEqD_refl, by uniqueness of the action), symmetric (actEqD_symm)
  and transitive wherever the middle correspondence acts (actEqD_trans). It is compatible with
  sums (actEqD_app: split the actions of G1 ++ H1 and G2 ++ H2 by Mot45 app_split and add) and
  with negatives (actEqD_neg); with Mot45 actEqD_cancel, negC gives inverses for ++ modulo ActEqD.
    * diff_add, add_rc, nat_trans, diff_trans, actEqD_refl, actEqD_symm, actEqD_trans, actEqD_app, actEqD_neg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot45

namespace Found.Mot46

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot39 (padd CorrC)
open Found.Mot41 (swap negC)
open Found.Mot43 (ActC actC_unique actC_app)
open Found.Mot45 (ActEqD app_split actC_neg_iff)

/-- Adding two difference equations. -/
theorem diff_add (a b c d : Nat × Nat) (h1 : a.1 + c.2 = c.1 + a.2) (h2 : b.1 + d.2 = d.1 + b.2) :
    (padd a b).1 + (padd c d).2 = (padd c d).1 + (padd a b).2 := by
  show a.1 + b.1 + (c.2 + d.2) = c.1 + d.1 + (a.2 + b.2)
  rw [Nat.add_add_add_comm, h1, h2, Nat.add_add_add_comm]

theorem add_rc : forall k a b : Nat, a + k = b + k -> a = b
  | 0, _, _, h => h
  | k + 1, a, b, h => add_rc k a b (Nat.succ.inj h)

theorem nat_trans (p q r s u v : Nat) (h1 : p + s = r + q) (h2 : r + v = u + s) : p + v = u + q := by
  have t : p + v + (r + s) = u + q + (r + s) := by
    rw [Nat.add_add_add_comm p v r s, Nat.add_comm v s, <- Nat.add_add_add_comm p s r v, h1, h2,
      Nat.add_add_add_comm r q u s, Nat.add_comm r u, <- Nat.add_add_add_comm u q r s]
  exact add_rc (r + s) _ _ t

theorem diff_trans (a b c : Nat × Nat) (h1 : a.1 + b.2 = b.1 + a.2) (h2 : b.1 + c.2 = c.1 + b.2) :
    a.1 + c.2 = c.1 + a.2 :=
  nat_trans a.1 a.2 b.1 b.2 c.1 c.2 h1 h2

section
variable {R : Type} (F : Fld R)

theorem actEqD_refl (X Y : PVar F.toCRing) (G : CorrC F X Y) : ActEqD F X Y G G := by
  intro Z W j pts n1 n2 h1 h2
  rw [actC_unique F X Y Z W j pts G n1 n2 h1 h2]

theorem actEqD_symm (X Y : PVar F.toCRing) (G1 G2 : CorrC F X Y) (h : ActEqD F X Y G1 G2) : ActEqD F X Y G2 G1 :=
  fun Z W j pts n1 n2 h1 h2 => (h Z W j pts n2 n1 h2 h1).symm

theorem actEqD_trans (X Y : PVar F.toCRing) (G1 G2 G3 : CorrC F X Y)
    (h2e : forall Z W j pts, Exists fun m => ActC F X Y Z W j pts G2 m)
    (h1 : ActEqD F X Y G1 G2) (h2 : ActEqD F X Y G2 G3) : ActEqD F X Y G1 G3 := by
  intro Z W j pts n1 n3 a1 a3
  have ⟨m, hm⟩ := h2e Z W j pts
  exact diff_trans n1 m n3 (h1 Z W j pts n1 m a1 hm) (h2 Z W j pts m n3 hm a3)

theorem actEqD_app (X Y : PVar F.toCRing) (G1 G2 H1 H2 : CorrC F X Y) (hG : ActEqD F X Y G1 G2) (hH : ActEqD F X Y H1 H2) :
    ActEqD F X Y (G1 ++ H1) (G2 ++ H2) := by
  intro Z W j pts n1 n2 a1 a2
  have ⟨⟨g1, hg1⟩, ⟨k1, hk1⟩⟩ := app_split F X Y Z W j pts G1 H1 n1 a1
  have ⟨⟨g2, hg2⟩, ⟨k2, hk2⟩⟩ := app_split F X Y Z W j pts G2 H2 n2 a2
  rw [actC_unique F X Y Z W j pts _ n1 _ a1 (actC_app F X Y Z W j pts G1 H1 g1 k1 hg1 hk1),
    actC_unique F X Y Z W j pts _ n2 _ a2 (actC_app F X Y Z W j pts G2 H2 g2 k2 hg2 hk2)]
  exact diff_add g1 k1 g2 k2 (hG Z W j pts g1 g2 hg1 hg2) (hH Z W j pts k1 k2 hk1 hk2)

theorem actEqD_neg (X Y : PVar F.toCRing) (G1 G2 : CorrC F X Y) (h : ActEqD F X Y G1 G2) :
    ActEqD F X Y (negC F G1) (negC F G2) := by
  intro Z W j pts n1 n2 a1 a2
  have t := h Z W j pts (swap n1) (swap n2) ((actC_neg_iff F X Y Z W j pts G1 n1).1 a1)
    ((actC_neg_iff F X Y Z W j pts G2 n2).1 a2)
  show n1.1 + n2.2 = n2.1 + n1.2
  have t' : n1.2 + n2.1 = n2.2 + n1.1 := t
  rw [Nat.add_comm n1.1, Nat.add_comm n2.1]
  exact t'.symm

end

end Found.Mot46

#print axioms Found.Mot46.diff_add
#print axioms Found.Mot46.add_rc
#print axioms Found.Mot46.nat_trans
#print axioms Found.Mot46.diff_trans
#print axioms Found.Mot46.actEqD_refl
#print axioms Found.Mot46.actEqD_symm
#print axioms Found.Mot46.actEqD_trans
#print axioms Found.Mot46.actEqD_app
#print axioms Found.Mot46.actEqD_neg

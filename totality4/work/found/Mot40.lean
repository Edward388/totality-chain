/-
  T333 piece Mot40. found/Mot40 -- the numerical composition of correspondence cycles is additive
  in each argument (ring of correspondences: distributivity).

  Concatenating correspondence cycles adds their numerical compositions against every test, in the
  first argument (compC_app: CompC of G1' ++ G2' is the sum of the two) and in the second
  (compRow_app, compC_app_r: CompC with G1 ++ G2 is the sum of the two). Sums are kept as
  (positive, negative) pairs; padd is associative and has (0, 0) as unit (padd_assoc, padd_zero,
  padd_comm4).
    * padd_assoc, zero_padd, padd_zero, padd_comm4, compC_app, compRow_app, compC_app_r.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot39

namespace Found.Mot40

open Found.Mot1 (Fld)
open Found.Mot2 (PVar)
open Found.Mot3 (Sub)
open Found.Mot7 (prodV)
open Found.Mot39 (padd CorrC CompRow CompC)

theorem padd_assoc (x y z : Nat × Nat) : padd (padd x y) z = padd x (padd y z) := by
  show (x.1 + y.1 + z.1, x.2 + y.2 + z.2) = (x.1 + (y.1 + z.1), x.2 + (y.2 + z.2))
  rw [Nat.add_assoc, Nat.add_assoc]

theorem zero_padd (x : Nat × Nat) : padd (0, 0) x = x := by
  show (0 + x.1, 0 + x.2) = x
  rw [Nat.zero_add, Nat.zero_add]

theorem padd_zero (x : Nat × Nat) : padd x (0, 0) = x := rfl

theorem padd_comm4 (a b c d : Nat × Nat) : padd (padd a b) (padd c d) = padd (padd a c) (padd b d) := by
  show (a.1 + b.1 + (c.1 + d.1), a.2 + b.2 + (c.2 + d.2)) = (a.1 + c.1 + (b.1 + d.1), a.2 + c.2 + (b.2 + d.2))
  rw [Nat.add_add_add_comm a.1 b.1 c.1 d.1, Nat.add_add_add_comm a.2 b.2 c.2 d.2]

section
variable {R : Type} (F : Fld R)

/-- Additivity in the first argument. -/
theorem compC_app (X Y Z : PVar F.toCRing) (G : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G1 G2 : CorrC F X Y) (n1 n2 : Nat × Nat),
    CompC F X Y Z G W j pts G1 n1 -> CompC F X Y Z G W j pts G2 n2 -> CompC F X Y Z G W j pts (G1 ++ G2) (padd n1 n2)
  | [], _, n1, n2, h1, h2 => by
    have e : n1 = (0, 0) := h1
    rw [e, zero_padd]
    exact h2
  | c' :: G1, G2, _, n2, h1, h2 => by
    have ⟨a, r, ha, hr, e⟩ := h1
    rw [e, padd_assoc]
    exact Exists.intro a (Exists.intro (padd r n2) (And.intro ha (And.intro (compC_app X Y Z G W j pts G1 G2 r n2 hr h2) rfl)))

/-- Additivity of one row in the second argument. -/
theorem compRow_app (X Y Z : PVar F.toCRing) (c' : (Nat × Nat) × Sub F.toCRing (prodV F.toCRing X Y))
    (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat) (pts : List (List R)) : forall (G1 G2 : CorrC F Y Z) (n1 n2 : Nat × Nat),
    CompRow F X Y Z c' W j pts G1 n1 -> CompRow F X Y Z c' W j pts G2 n2 -> CompRow F X Y Z c' W j pts (G1 ++ G2) (padd n1 n2)
  | [], _, n1, n2, h1, h2 => by
    have e : n1 = (0, 0) := h1
    rw [e, zero_padd]
    exact h2
  | c :: G1, G2, _, n2, h1, h2 => by
    have ⟨k, r, hk, hr, e⟩ := h1
    rw [e, padd_assoc]
    exact Exists.intro k (Exists.intro (padd r n2) (And.intro hk (And.intro (compRow_app X Y Z c' W j pts G1 G2 r n2 hr h2) rfl)))

/-- Additivity in the second argument. -/
theorem compC_app_r (X Y Z : PVar F.toCRing) (G1 G2 : CorrC F Y Z) (W : Sub F.toCRing (prodV F.toCRing X Z)) (j : Nat)
    (pts : List (List R)) : forall (G' : CorrC F X Y) (n1 n2 : Nat × Nat),
    CompC F X Y Z G1 W j pts G' n1 -> CompC F X Y Z G2 W j pts G' n2 -> CompC F X Y Z (G1 ++ G2) W j pts G' (padd n1 n2)
  | [], n1, n2, h1, h2 => by
    have e1 : n1 = (0, 0) := h1
    have e2 : n2 = (0, 0) := h2
    rw [e1, e2]
    rfl
  | c' :: G', _, _, h1, h2 => by
    have ⟨a1, r1, ha1, hr1, e1⟩ := h1
    have ⟨a2, r2, ha2, hr2, e2⟩ := h2
    rw [e1, e2, padd_comm4]
    exact Exists.intro (padd a1 a2) (Exists.intro (padd r1 r2)
      (And.intro (compRow_app F X Y Z c' W j pts G1 G2 a1 a2 ha1 ha2)
        (And.intro (compC_app_r X Y Z G1 G2 W j pts G' r1 r2 hr1 hr2) rfl)))

end

end Found.Mot40

#print axioms Found.Mot40.padd_assoc
#print axioms Found.Mot40.zero_padd
#print axioms Found.Mot40.padd_zero
#print axioms Found.Mot40.padd_comm4
#print axioms Found.Mot40.compC_app
#print axioms Found.Mot40.compRow_app
#print axioms Found.Mot40.compC_app_r

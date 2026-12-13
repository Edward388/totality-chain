/-
  T330 piece 1117. found/Pnp1117 -- the co-levels and the middle levels are closed under the
  Boolean operations (route (a)-3: PiK k L means that the complement of L is at level k; by
  Pnp1114 and the de Morgan laws PiK k is closed under intersection and union; the middle class
  DeltaK k (both SigK k and PiK k) is closed under intersection, union and complement).

  PiK, DeltaK; not_and, not_or, pi_and, pi_or, delta_and, delta_or, delta_not.
    * PiK, DeltaK; not_and, not_or, pi_and, pi_or, delta_and, delta_or, delta_not.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1114

namespace Found.Pnp1117

open Found.Pnp914 (SigK)
open Found.Pnp1086 (sigK_congr)
open Found.Pnp1114 (sig_bool)

def PiK (k : Nat) (L : List Bool -> Bool) : Prop := SigK k (fun x => !(L x))
def DeltaK (k : Nat) (L : List Bool -> Bool) : Prop := SigK k L /\ PiK k L

theorem not_and (a b : Bool) : (!(a && b)) = ((!a) || (!b)) := by cases a <;> cases b <;> rfl
theorem not_or (a b : Bool) : (!(a || b)) = ((!a) && (!b)) := by cases a <;> cases b <;> rfl

theorem pi_and (k : Nat) (A B : List Bool -> Bool) (hA : PiK k A) (hB : PiK k B) : PiK k (fun x => A x && B x) :=
  sigK_congr k _ _ ((sig_bool k).2 _ _ hA hB) (fun x => (not_and (A x) (B x)).symm)

theorem pi_or (k : Nat) (A B : List Bool -> Bool) (hA : PiK k A) (hB : PiK k B) : PiK k (fun x => A x || B x) :=
  sigK_congr k _ _ ((sig_bool k).1 _ _ hA hB) (fun x => (not_or (A x) (B x)).symm)

theorem delta_and (k : Nat) (A B : List Bool -> Bool) (hA : DeltaK k A) (hB : DeltaK k B) :
    DeltaK k (fun x => A x && B x) :=
  ⟨(sig_bool k).1 _ _ hA.1 hB.1, pi_and k A B hA.2 hB.2⟩

theorem delta_or (k : Nat) (A B : List Bool -> Bool) (hA : DeltaK k A) (hB : DeltaK k B) :
    DeltaK k (fun x => A x || B x) :=
  ⟨(sig_bool k).2 _ _ hA.1 hB.1, pi_or k A B hA.2 hB.2⟩

theorem delta_not (k : Nat) (A : List Bool -> Bool) (hA : DeltaK k A) : DeltaK k (fun x => !(A x)) :=
  ⟨hA.2, sigK_congr k _ _ hA.1 (fun x => by show A x = !(!(A x)); cases A x <;> rfl)⟩

end Found.Pnp1117

#print axioms Found.Pnp1117.not_and
#print axioms Found.Pnp1117.not_or
#print axioms Found.Pnp1117.pi_and
#print axioms Found.Pnp1117.pi_or
#print axioms Found.Pnp1117.delta_and
#print axioms Found.Pnp1117.delta_or
#print axioms Found.Pnp1117.delta_not

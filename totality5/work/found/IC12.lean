/-
  T153 ((infinity,1)-categories), part 12. found/IC12 — index identities for
  joins: the faces and degeneracies of the big simplex [a+1+m] are joins of
  faces/degeneracies with identities (front ones J(δ_i, id) = δ_i, back ones
  J(id, δ_j) = δ_(j+a+1)), and the identity-function maps castD between
  dimensions that are equal only propositionally (to compare simplices of
  X_(a+1+m) with simplices of X_(D+2) without type casts).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC11

namespace Found

namespace IC

open Simp

/-- the identity function as a map [a] -> [b] when a <= b -/
def castD (a b : Nat) (h : a ≤ b) : DHom a b := ⟨fun i => i, fun _ _ => Nat.le_succ _, fun _ hi => Nat.le_trans hi h⟩

theorem add1_comm (a j : Nat) : a + 1 + j = j + (a + 1) := Nat.add_comm _ _

/-- front faces of the big simplex -/
theorem J_face_front {n' : Nat} (m : Nat) {i : Nat} (hi : i ≤ n' + 1) (p : Nat) :
    (J (face n' i) (dId m)).f p = sk i p :=
  match split_ic (n' + 1) p with
  | .inl h => jmap_front _ _ h
  | .inr ⟨j, e⟩ => by
    show jmap _ _ p = sk i p
    rw [e, jmap_back, sk_ge (Nat.le_trans hi (Nat.le_add_left _ j))]
    show n' + 1 + 1 + j = j + (n' + 1) + 1
    rw [Nat.add_comm (n' + 1 + 1) j]
    rfl

/-- back faces of the big simplex -/
theorem J_face_back (N : Nat) {m' j : Nat} (p : Nat) :
    (J (dId N) (face m' j)).f p = sk (j + (N + 1)) p :=
  match split_ic (N + 1) p with
  | .inl h => by
    show jmap _ _ p = _
    rw [jmap_front _ _ h, sk_lt (Nat.lt_of_lt_of_le h (Nat.le_add_left _ j))]
    rfl
  | .inr ⟨q, e⟩ => by
    show jmap _ _ p = _
    rw [e, jmap_back]
    show N + 1 + sk j q = sk (j + (N + 1)) (q + (N + 1))
    match Nat.lt_or_ge q j with
    | .inl h => rw [sk_lt h, sk_lt (Nat.add_lt_add_right h _), Nat.add_comm]
    | .inr h => rw [sk_ge h, sk_ge (Nat.add_le_add_right h _), Nat.add_comm (N + 1) (q + 1), Nat.succ_add]

/-- front degeneracies of the big simplex -/
theorem J_degen_front {n' : Nat} (m : Nat) {i : Nat} (hi : i ≤ n') (p : Nat) :
    (J (degen n' i hi) (dId m)).f p = dg i p :=
  match split_ic (n' + 1 + 1) p with
  | .inl h => jmap_front _ _ h
  | .inr ⟨j, e⟩ => by
    show jmap _ _ p = dg i p
    rw [e, jmap_back, dg_ge (Nat.le_trans (Nat.succ_le_succ hi) (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ j)))]
    show n' + 1 + j = Nat.pred (j + (n' + 1 + 1))
    rw [Nat.add_comm (n' + 1) j]
    rfl

/-- back degeneracies of the big simplex -/
theorem J_degen_back (N : Nat) {m' j : Nat} (hj : j ≤ m') (p : Nat) :
    (J (dId N) (degen m' j hj)).f p = dg (j + (N + 1)) p :=
  match split_ic (N + 1) p with
  | .inl h => by
    show jmap _ _ p = _
    rw [jmap_front _ _ h, dg_lt (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_left _ j) (Nat.le_succ _)))]
    rfl
  | .inr ⟨q, e⟩ => by
    show jmap _ _ p = _
    rw [e, jmap_back]
    show N + 1 + dg j q = dg (j + (N + 1)) (q + (N + 1))
    match Nat.lt_or_ge q (j + 1) with
    | .inl h =>
      rw [dg_lt h, dg_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right h (N + 1)) (Nat.le_of_eq (Nat.succ_add j (N + 1)))),
        Nat.add_comm]
    | .inr h =>
      have h' : j + (N + 1) + 1 ≤ q + (N + 1) :=
        Nat.le_trans (Nat.le_of_eq (Nat.succ_add j (N + 1)).symm) (Nat.add_le_add_right h _)
      rw [dg_ge h, dg_ge h']
      match q, h with
      | q' + 1, _ =>
        show N + 1 + q' = Nat.pred (q' + 1 + (N + 1))
        rw [Nat.succ_add q' (N + 1)]
        exact Nat.add_comm (N + 1) q'

end IC

end Found

#print axioms Found.IC.J_face_front
#print axioms Found.IC.J_face_back
#print axioms Found.IC.J_degen_front
#print axioms Found.IC.J_degen_back
#print axioms Found.IC.add1_comm

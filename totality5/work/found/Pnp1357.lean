/-
  T330 piece 1357. found/Pnp1357 -- a claim entry as a pointer source (route (a)-2, step (viii),
  PNP_MAP note 91 progress 51, way (b)): instead of a node field in the load record that must then be
  compared with the claim, the claim entry itself names the source node. fixC says what the entry
  gives: a set flag gives its node number, a clear flag with an all-zero number gives the empty field
  (value 0, node 0 = no earlier toucher), anything else is refused. CPtrAt q o c e Nn is two
  instructions: pop the flag; on a set flag go on to e with the number left in c; on a clear flag
  drain c while its bits are zero and go on to e when it is empty. cptr_run: it ends at e with c
  holding the field fixC gives, or at Nn when fixC refuses, within |entry| + 1 steps, keeping every
  other register. fixC_val: the value of the given field is the claimed node, or 0 for a clear flag.

  fixC, CPtrAt; cptr_run, fixC_val.
    * fixC, CPtrAt; cptr_run, fixC_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1356

namespace Found.Pnp1357

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1354 (allF zero_run)
open Found.Pnp1356 (allF_val)

/-- The source field a claim entry gives. -/
def fixC : List Bool -> Option (List Bool)
  | [] => none
  | true :: u => some u
  | false :: u => match allF u with
    | true => some []
    | false => none

/-- The target of the run: e when the entry gives a field, Nn otherwise. -/
def tgtC (e Nn : Nat) : Option (List Bool) -> Nat
  | some _ => e
  | none => Nn

/-- The field left in the register (empty when refused). -/
def fldC : Option (List Bool) -> List Bool
  | some l => l
  | none => []

structure CPtrAt (q : List IIns) (o c e Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Nn (o + 1) e))
  i1 : inthI q (o + 1) = some (.base (.pop c e (o + 1) Nn))

/-- Turning a claim entry into a pointer source. -/
theorem cptr_run (xs : List (List Bool)) (q : List IIns) (o c e Nn : Nat) (h : CPtrAt q o c e Nn)
    (l : List Bool) (x : Nat -> List Bool) (hx : x c = l) :
    Exists fun N => Exists fun y => N <= l.length + 1 /\ IRuns xs q N o x (tgtC e Nn (fixC l)) y /\
      (forall f, fixC l = some f -> y c = f) /\ forall i, Nat.beq i c = false -> y i = x i := by
  cases l with
  | nil => exact ⟨1, x, Nat.le_refl 1, irun1_pop_nil xs q o c Nn (o + 1) e h.i0 x hx,
      (fun _ hf => nomatch hf), fun _ _ => rfl⟩
  | cons b u =>
    have s0 := irun1_pop_cons xs q o c Nn (o + 1) e h.i0 x b u hx
    cases b with
    | true =>
      exact ⟨1, upd x c u, Nat.le_add_left 1 _, s0,
        (fun f hf => by cases hf; exact upd_same x c u), fun i hi => upd_other x c i u hi⟩
    | false =>
      obtain ⟨N, y, bN, R, ok, yk⟩ := zero_run xs q (o + 1) c e Nn h.i1 u (upd x c u) (upd_same x c u)
      have e1 : 1 + N <= (u.length + 1) + 1 :=
        Nat.le_trans (Nat.add_le_add_left bN 1) (Nat.le_of_eq (Nat.add_comm 1 _))
      have k1 : forall i, Nat.beq i c = false -> y i = x i := fun i hi => by
        rw [yk i hi]; exact upd_other x c i u hi
      cases hu : allF u with
      | true =>
        rw [hu] at R
        have ef : fixC (false :: u) = some [] := by show (match allF u with | true => some [] | false => none) = some []; rw [hu]
        rw [ef]
        exact ⟨1 + N, y, e1, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R,
          (fun f hf => by cases hf; exact ok hu), k1⟩
      | false =>
        rw [hu] at R
        have ef : fixC (false :: u) = none := by show (match allF u with | true => some [] | false => none) = none; rw [hu]
        rw [ef]
        exact ⟨1 + N, y, e1, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, (fun _ hf => nomatch hf), k1⟩

/-- The value of the given field: the claimed node, or 0 for a clear flag. -/
theorem fixC_val (l f : List Bool) (h : fixC l = some f) :
    (Exists fun u => l = true :: u /\ f = u) \/ (Exists fun u => l = false :: u /\ binV u = 0 /\ f = []) := by
  cases l with
  | nil => exact nomatch h
  | cons b u =>
    cases b with
    | true => cases h; exact Or.inl ⟨_, rfl, rfl⟩
    | false =>
      cases hu : allF u with
      | true =>
        have ef : fixC (false :: u) = some [] := by show (match allF u with | true => some [] | false => none) = some []; rw [hu]
        rw [ef] at h; cases h
        exact Or.inr ⟨u, rfl, allF_val u hu, rfl⟩
      | false =>
        have ef : fixC (false :: u) = none := by show (match allF u with | true => some [] | false => none) = none; rw [hu]
        rw [ef] at h; exact nomatch h

end Found.Pnp1357

#print axioms Found.Pnp1357.cptr_run
#print axioms Found.Pnp1357.fixC_val

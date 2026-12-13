/-
  T330 piece 1212. found/Pnp1212 -- a register pass ignores reads of other registers (route (a)-2,
  PNP_MAP note 91 progress 21, step (v-3), fix A: a read effect rd k i with i different from r
  neither changes the stack of the pass for r nor adds a check to it, so the pass for r is the same
  when such an effect is replaced by the empty effect; with it the two header reads of nf, which
  read the registers K and c, can be dropped from the passes for every r other than K and c).

  ERel; erel_step, erel_check, passE_rel.
    * ERel; erel_step, erel_check, passE_rel.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp828

namespace Found.Pnp1212

open Found.Pnp786 (Ev)
open Found.Pnp825 (Eff effStep regE)
open Found.Pnp828 (passE stepE)

/-- The same effect, or a read of a register other than r against the empty effect. -/
def ERel (r : Nat) (e e' : Eff) : Prop :=
  e = e' \/ (Exists fun k => Exists fun i => e = .rd k i /\ Nat.beq i r = false /\ e' = .none)

theorem erel_step (r : Nat) (s : List Bool) (e e' : Eff) (h : ERel r e e') : effStep r s e = effStep r s e' := by
  cases h with
  | inl h => rw [h]
  | inr h =>
    obtain ⟨k, i, h1, _, h3⟩ := h
    rw [h1, h3]; rfl

theorem erel_check (xs : List (List Bool)) (lg : Nat -> Ev) (ef ef' : Nat -> Eff) (r t : Nat) (s : List Bool)
    (h : ERel r (ef t) (ef' t)) : stepE xs lg ef r t s = stepE xs lg ef' r t s := by
  cases h with
  | inl h =>
    show (match regE (ef t) with
      | none => true
      | some r' => match Nat.beq r' r with
        | false => true
        | true => Found.Pnp789.eqO (lg t).out (Found.Pnp825.outE xs s (ef t))) =
      (match regE (ef' t) with
      | none => true
      | some r' => match Nat.beq r' r with
        | false => true
        | true => Found.Pnp789.eqO (lg t).out (Found.Pnp825.outE xs s (ef' t)))
    rw [h]
  | inr h =>
    obtain ⟨k, i, h1, h2, h3⟩ := h
    show (match regE (ef t) with
      | none => true
      | some r' => match Nat.beq r' r with
        | false => true
        | true => Found.Pnp789.eqO (lg t).out (Found.Pnp825.outE xs s (ef t))) =
      (match regE (ef' t) with
      | none => true
      | some r' => match Nat.beq r' r with
        | false => true
        | true => Found.Pnp789.eqO (lg t).out (Found.Pnp825.outE xs s (ef' t)))
    rw [h1, h3]
    show (match Nat.beq i r with
      | false => true
      | true => Found.Pnp789.eqO (lg t).out (Found.Pnp825.outE xs s (.rd k i))) = true
    rw [h2]

theorem passE_rel (xs : List (List Bool)) (x0 : Nat -> List Bool) (lg : Nat -> Ev) (ef ef' : Nat -> Eff) (r : Nat) :
    forall T, (forall t, t < T -> ERel r (ef t) (ef' t)) -> passE xs x0 lg ef r T = passE xs x0 lg ef' r T
  | 0, _ => rfl
  | T + 1, h => by
    show (match passE xs x0 lg ef r T with
      | (s, f) => (effStep r s (ef T), f && stepE xs lg ef r T s)) =
      (match passE xs x0 lg ef' r T with
      | (s, f) => (effStep r s (ef' T), f && stepE xs lg ef' r T s))
    rw [passE_rel xs x0 lg ef ef' r T (fun t ht => h t (Nat.lt_succ_of_lt ht))]
    cases passE xs x0 lg ef' r T with
    | mk s f =>
      show (effStep r s (ef T), f && stepE xs lg ef r T s) = (effStep r s (ef' T), f && stepE xs lg ef' r T s)
      rw [erel_step r s _ _ (h T (Nat.lt_succ_self T)), erel_check xs lg ef ef' r T s (h T (Nat.lt_succ_self T))]

end Found.Pnp1212

#print axioms Found.Pnp1212.erel_step
#print axioms Found.Pnp1212.erel_check
#print axioms Found.Pnp1212.passE_rel

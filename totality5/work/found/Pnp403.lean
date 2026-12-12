/-
  T330 piece 403. found/Pnp403 -- reading and pushing bit lists with program trees (direction
  TM -> RM of P_RM = P_TM).

  The meaning of a program tree depends on the registers only pointwise (tree_congr). Two tree
  builders:
    * pushL r l t pushes the bits of l on register r (so that r holds l ++ old) and goes on with t:
      push_sem (|l| more steps);
    * rd r k f emp pops k bits from register r and goes on with f (the bits read); if r is empty at
      the first pop it goes on with emp, registers unchanged: rd_sem (k more steps), rd_empty.
    * upd_upd: writing a register twice keeps the last write.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp402
import found.Pnp329

namespace Found.Pnp403

open Found.Pnp20 (upd upd_same upd_other upd_eqv)
open Found.Pnp402 (PT tgT rgT stT brT)

/-- The meaning of a tree is pointwise in the registers. -/
theorem tree_congr : forall (t : PT) (x y : Nat -> List Bool), (forall i, x i = y i) ->
    tgT t x = tgT t y /\ (forall i, rgT t x i = rgT t y i) /\ stT t x = stT t y
  | .jmpTo _, _, _, h => ⟨rfl, h, rfl⟩
  | .push r b t, x, y, h => by
    have h' : forall i, upd x r (b :: x r) i = upd y r (b :: y r) i := by
      intro i
      rw [h r]
      exact upd_eqv x y h r _ i
    have ⟨e1, e2, e3⟩ := tree_congr t _ _ h'
    exact ⟨e1, e2, congrArg Nat.succ e3⟩
  | .pop r e z o, x, y, h => by
    show brT (x r) (tgT e x) (fun l => tgT z (upd x r l)) (fun l => tgT o (upd x r l)) =
        brT (y r) (tgT e y) (fun l => tgT z (upd y r l)) (fun l => tgT o (upd y r l)) /\
      (forall i, brT (x r) (rgT e x) (fun l => rgT z (upd x r l)) (fun l => rgT o (upd x r l)) i =
        brT (y r) (rgT e y) (fun l => rgT z (upd y r l)) (fun l => rgT o (upd y r l)) i) /\
      brT (x r) (stT e x) (fun l => stT z (upd x r l)) (fun l => stT o (upd x r l)) + 1 =
        brT (y r) (stT e y) (fun l => stT z (upd y r l)) (fun l => stT o (upd y r l)) + 1
    rw [← h r]
    cases x r with
    | nil =>
      have ⟨e1, e2, e3⟩ := tree_congr e x y h
      exact ⟨e1, e2, congrArg Nat.succ e3⟩
    | cons bit l =>
      cases bit with
      | false =>
        have ⟨e1, e2, e3⟩ := tree_congr z _ _ (upd_eqv x y h r l)
        exact ⟨e1, e2, congrArg Nat.succ e3⟩
      | true =>
        have ⟨e1, e2, e3⟩ := tree_congr o _ _ (upd_eqv x y h r l)
        exact ⟨e1, e2, congrArg Nat.succ e3⟩

theorem upd_upd (x : Nat -> List Bool) (r : Nat) (v w : List Bool) : forall i, upd (upd x r v) r w i = upd x r w i := by
  intro i
  cases e : Nat.beq i r with
  | true =>
    have ei : i = r := Found.Pnp329.beq_eq i r e
    rw [ei, upd_same, upd_same]
  | false =>
    rw [upd_other _ r i w e, upd_other _ r i v e, upd_other _ r i w e]

/-- Push the bits of l on register r (r then holds l ++ old), then t. -/
def pushL (r : Nat) : List Bool -> PT -> PT
  | [], t => t
  | b :: l, t => pushL r l (.push r b t)

theorem push_sem (r : Nat) : forall (l : List Bool) (t : PT) (x : Nat -> List Bool),
    tgT (pushL r l t) x = tgT t (upd x r (l ++ x r)) /\
    (forall i, rgT (pushL r l t) x i = rgT t (upd x r (l ++ x r)) i) /\
    stT (pushL r l t) x = stT t (upd x r (l ++ x r)) + l.length
  | [], t, x => by
    have h : forall i, x i = upd x r ([] ++ x r) i := by
      intro i
      cases e : Nat.beq i r with
      | true =>
        have ei : i = r := Found.Pnp329.beq_eq i r e
        subst ei
        exact (upd_same x i ([] ++ x i)).symm
      | false => exact (upd_other x r i _ e).symm
    have ⟨e1, e2, e3⟩ := tree_congr t _ _ h
    exact ⟨e1, e2, e3⟩
  | b :: l, t, x => by
    have ⟨e1, e2, e3⟩ := push_sem r l (.push r b t) x
    have h : forall i, upd (upd x r (l ++ x r)) r (b :: upd x r (l ++ x r) r) i = upd x r ((b :: l) ++ x r) i := by
      intro i
      rw [upd_upd, upd_same]
      rfl
    have ⟨f1, f2, f3⟩ := tree_congr t _ _ h
    refine ⟨e1.trans f1, fun i => (e2 i).trans (f2 i), ?_⟩
    exact e3.trans ((congrArg (fun z => z + 1 + l.length) f3).trans (Nat.add_right_comm _ 1 l.length))

/-- Pop k bits from register r and go on with f of the bits read; emp if r is empty. -/
def rd (r : Nat) (emp : PT) : Nat -> (List Bool -> PT) -> PT
  | 0, f => f []
  | k + 1, f => .pop r emp (rd r emp k (fun l => f (false :: l))) (rd r emp k (fun l => f (true :: l)))

theorem rd_sem (r : Nat) (emp : PT) : forall (k : Nat) (f : List Bool -> PT) (x : Nat -> List Bool)
    (l rest : List Bool), l.length = k -> x r = l ++ rest ->
    tgT (rd r emp k f) x = tgT (f l) (upd x r rest) /\
    (forall i, rgT (rd r emp k f) x i = rgT (f l) (upd x r rest) i) /\
    stT (rd r emp k f) x = stT (f l) (upd x r rest) + k
  | 0, f, x, [], rest, _, hx => by
    have h : forall i, x i = upd x r rest i := by
      intro i
      cases e : Nat.beq i r with
      | true =>
        have ei : i = r := Found.Pnp329.beq_eq i r e
        subst ei
        exact hx.trans (upd_same x i rest).symm
      | false => exact (upd_other x r i _ e).symm
    have ⟨e1, e2, e3⟩ := tree_congr (f []) _ _ h
    exact ⟨e1, e2, e3⟩
  | 0, _, _, _ :: _, _, hl, _ => nomatch hl
  | _ + 1, _, _, [], _, hl, _ => nomatch hl
  | k + 1, f, x, b :: l, rest, hl, hx => by
    have hl' : l.length = k := Nat.succ.inj hl
    have hy : upd x r (l ++ rest) r = l ++ rest := upd_same x r _
    have hc : forall i, upd (upd x r (l ++ rest)) r rest i = upd x r rest i := upd_upd x r _ rest
    cases b with
    | false =>
      have ⟨e1, e2, e3⟩ := rd_sem r emp k (fun l => f (false :: l)) (upd x r (l ++ rest)) l rest hl' hy
      have ⟨f1, f2, f3⟩ := tree_congr (f (false :: l)) _ _ hc
      show brT (x r) _ _ _ = _ /\ (forall i, brT (α := Nat -> List Bool) (x r) _ _ _ i = _) /\ brT (x r) _ _ _ + 1 = _
      rw [hx]
      refine ⟨e1.trans f1, fun i => (e2 i).trans (f2 i), ?_⟩
      exact congrArg (fun z => z + 1) (e3.trans (congrArg (fun z => z + k) f3))
    | true =>
      have ⟨e1, e2, e3⟩ := rd_sem r emp k (fun l => f (true :: l)) (upd x r (l ++ rest)) l rest hl' hy
      have ⟨f1, f2, f3⟩ := tree_congr (f (true :: l)) _ _ hc
      show brT (x r) _ _ _ = _ /\ (forall i, brT (α := Nat -> List Bool) (x r) _ _ _ i = _) /\ brT (x r) _ _ _ + 1 = _
      rw [hx]
      refine ⟨e1.trans f1, fun i => (e2 i).trans (f2 i), ?_⟩
      exact congrArg (fun z => z + 1) (e3.trans (congrArg (fun z => z + k) f3))

/-- An empty register at the first pop: go on with emp. -/
theorem rd_empty (r : Nat) (emp : PT) (k : Nat) (f : List Bool -> PT) (x : Nat -> List Bool) (hx : x r = []) :
    tgT (rd r emp (k + 1) f) x = tgT emp x /\ (forall i, rgT (rd r emp (k + 1) f) x i = rgT emp x i) /\
    stT (rd r emp (k + 1) f) x = stT emp x + 1 := by
  show brT (x r) _ _ _ = _ /\ (forall i, brT (α := Nat -> List Bool) (x r) _ _ _ i = _) /\ brT (x r) _ _ _ + 1 = _
  rw [hx]
  exact ⟨rfl, fun _ => rfl, rfl⟩

end Found.Pnp403

#print axioms Found.Pnp403.tree_congr
#print axioms Found.Pnp403.upd_upd
#print axioms Found.Pnp403.push_sem
#print axioms Found.Pnp403.rd_sem
#print axioms Found.Pnp403.rd_empty

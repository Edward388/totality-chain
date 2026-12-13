/-
  T330 piece 1176. found/Pnp1176 -- spending blocks (route (a)-2, PNP_MAP note 91 progress 11,
  step (s3): a block spends c from the budget register L if, from every state with the invariant
  P, with c + e ones on L it reaches Ok within K c + K' steps leaving e ones on L and every other
  register as it was (SpendOK), and with e < c ones it reaches Fail (SpendFail). The block ConsAt of
  Pnp1175 spends |r| (cons_spend); outer loops of Pnp1177 compose spending blocks into products).

  SpendOK, SpendFail, keep_LP, cons_spend.
    * SpendOK, SpendFail; keep_all, cons_spendOK, cons_spendFail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1175
import found.Pnp758

namespace Found.Pnp1176

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp810 (trs)
open Found.Pnp1175 (ConsAt cons_ok cons_fail)

def SpendOK (xs : List (List Bool)) (q : List IIns) (o Ok L c K K' : Nat) (P : (Nat -> List Bool) -> Prop) : Prop :=
  forall x e, P x -> x L = trs (c + e) -> Exists fun N => Exists fun y => N <= K * c + K' /\ IRuns xs q N o x Ok y /\
    y L = trs e /\ forall j, Nat.beq j L = false -> y j = x j

def SpendFail (xs : List (List Bool)) (q : List IIns) (o Fail L c : Nat) (P : (Nat -> List Bool) -> Prop) : Prop :=
  forall x e, P x -> x L = trs e -> e < c -> Exists fun N => Exists fun y => IRuns xs q N o x Fail y

/-- Registers that are kept outside r, s, L and equal at r and s are equal outside L. -/
theorem keep_all (x y : Nat -> List Bool) (r s L : Nat) (hr : y r = x r) (hs : y s = x s)
    (hk : forall j, Nat.beq j r = false -> Nat.beq j s = false -> Nat.beq j L = false -> y j = x j) :
    forall j, Nat.beq j L = false -> y j = x j := by
  intro j jL
  cases e1 : Nat.beq j r with
  | true => rw [Found.Pnp758.eq_of_beq' j r e1]; exact hr
  | false =>
    cases e2 : Nat.beq j s with
    | true => rw [Found.Pnp758.eq_of_beq' j s e2]; exact hs
    | false => exact hk j e1 e2 jL

section
variable (xs : List (List Bool)) (q : List IIns) (o r s L Fail Ok : Nat) (h : ConsAt q o r s L Fail Ok)
  (hrs : Nat.beq r s = false) (hrL : Nat.beq r L = false) (hsL : Nat.beq s L = false)

include h hrs hrL hsL in
theorem cons_spendOK (a : Nat) : SpendOK xs q o Ok L a 7 2 (fun x => x r = trs a /\ x s = []) := by
  intro x e hP hL
  obtain ⟨y, R, yr, ys, yL, yk⟩ := cons_ok xs q o r s L Fail Ok h hrs hrL hsL a e x hP.1 hP.2 hL
  exact ⟨7 * a + 2, y, Nat.le_refl _, R, yL, keep_all x y r s L (yr.trans hP.1.symm) (ys.trans hP.2.symm) yk⟩

include h hrs hrL hsL in
theorem cons_spendFail (a : Nat) : SpendFail xs q o Fail L a (fun x => x r = trs a /\ x s = []) := by
  intro x e hP hL he
  obtain ⟨d, hd⟩ := Nat.le.dest he
  obtain ⟨y, R⟩ := cons_fail xs q o r s L Fail Ok h hrs hrL hsL e d x (hP.1.trans (congrArg trs hd.symm)) hL
  exact ⟨_, y, R⟩

end

end Found.Pnp1176

#print axioms Found.Pnp1176.keep_all
#print axioms Found.Pnp1176.cons_spendOK
#print axioms Found.Pnp1176.cons_spendFail

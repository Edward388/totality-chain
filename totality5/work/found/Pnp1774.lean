/-
  T330 piece 1774. found/Pnp1774 -- the delayed program is closed and well formed (route (a)-2, PNP_MAP
  note 91 progress 425, completeness step H7-f1): the delayed program dlyP P n (Pnp1772) has length
  |P| + 1 + n (len_dly); every new instruction is a jump to at most |P| + 1 + n (dly_jmp), so with P
  closed the delayed program is closed (closed_dly), and its push, pop and read instructions are those
  of P, so the register bound ProgOK (Pnp1256) carries over (ok_dly).

  len_dlyL, len_dly, dly_jmp, okT_mono, closed_dly, ok_dly.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1773
import found.Pnp1256

namespace Found.Pnp1774

set_option autoImplicit false

open Found.Pnp20 (Cfg Ins)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1516 (ClosedP okT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1772 (dlyL dlyP)

theorem len_app {α : Type} : forall (A B : List α), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_app A B, Nat.add_right_comm]

theorem len_dlyL : forall (a n : Nat), (dlyL a n).length = n
  | _, 0 => rfl
  | _, 0 + 1 => rfl
  | a, m + 1 + 1 => by
    show (dlyL (a + 1) (m + 1)).length + 1 = m + 1 + 1
    rw [len_dlyL (a + 1) (m + 1)]

theorem len_dly (P : List IIns) (n : Nat) : (dlyP P n).length = P.length + 1 + n := by
  show (P ++ (IIns.base (Ins.jmp P.length) :: dlyL (P.length + 1) n)).length = _
  rw [len_app]
  show P.length + ((dlyL (P.length + 1) n).length + 1) = _
  rw [len_dlyL, Nat.add_comm n 1, Nat.add_assoc]

theorem dly_jmp : forall (a n j : Nat) (x : IIns), inthI (dlyL a n) j = some x ->
    Exists fun l => x = IIns.base (Ins.jmp l) /\ l <= a + n
  | _, 0, _, _, h => by cases h
  | a, 0 + 1, 0, x, h => ⟨0, (Option.some.inj h).symm, Nat.zero_le _⟩
  | _, 0 + 1, j + 1, _, h => by
    have e : inthI ([] : List IIns) j = none := rfl
    have h' : inthI ([] : List IIns) j = _ := h
    rw [e] at h'
    cases h'
  | a, m + 1 + 1, 0, x, h => ⟨a + 1, (Option.some.inj h).symm,
      Nat.succ_le_succ (Nat.le_add_right a (m + 1))⟩
  | a, m + 1 + 1, j + 1, x, h => by
    obtain ⟨l, hx, hl⟩ := dly_jmp (a + 1) (m + 1) j x h
    refine ⟨l, hx, ?_⟩
    rw [Nat.add_right_comm a 1 (m + 1)] at hl
    exact hl

theorem ble_mono (e L L' : Nat) (h : Nat.ble e L = true) (hL : L <= L') : Nat.ble e L' = true :=
  Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h) hL)

theorem and3_mono (e z o L L' : Nat) (hL : L <= L')
    (h : (Nat.ble e L && (Nat.ble z L && Nat.ble o L)) = true) :
    (Nat.ble e L' && (Nat.ble z L' && Nat.ble o L')) = true := by
  cases he : Nat.ble e L with
  | false => rw [he] at h; exact Bool.noConfusion h
  | true =>
    cases hz : Nat.ble z L with
    | false => rw [he, hz] at h; exact Bool.noConfusion h
    | true =>
      cases ho : Nat.ble o L with
      | false => rw [he, hz, ho] at h; exact Bool.noConfusion h
      | true =>
        rw [ble_mono e L L' he hL, ble_mono z L L' hz hL, ble_mono o L L' ho hL]
        rfl

theorem okT_mono (L L' : Nat) (hL : L <= L') : forall ins, okT L ins = true -> okT L' ins = true
  | .base (.push _ _), _ => rfl
  | .base (.pop _ e z o), h => and3_mono e z o L L' hL h
  | .base (.jmp l), h => ble_mono l L L' h hL
  | .rdx _ _ e z o, h => and3_mono e z o L L' hL h

theorem app_some : forall (A B : List IIns) (i : Nat) (x : IIns), inthI (A ++ B) i = some x ->
    inthI A i = some x \/ Exists fun j => inthI B j = some x
  | [], _, i, _, h => Or.inr ⟨i, h⟩
  | _ :: _, _, 0, _, h => Or.inl h
  | _ :: A, B, i + 1, x, h => app_some A B i x h

theorem closed_dly (P : List IIns) (hP : ClosedP P) (n : Nat) : ClosedP (dlyP P n) := by
  intro i ins h
  rw [len_dly]
  cases app_some P _ i ins h with
  | inl hp => exact okT_mono P.length _ (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ n)) ins (hP i ins hp)
  | inr q =>
    obtain ⟨j, hj⟩ := q
    cases j with
    | zero =>
      rw [<- Option.some.inj hj]
      exact Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ n))
    | succ j =>
      obtain ⟨l, hx, hl⟩ := dly_jmp (P.length + 1) n j ins hj
      rw [hx]
      exact Nat.ble_eq_true_of_le hl

theorem ok_dly (mw : Nat) (xw : List (List Bool)) (P : List IIns) (k n : Nat) (hok : ProgOK mw xw P k) :
    ProgOK mw xw (dlyP P n) k := by
  have tail : forall (j : Nat) (x : IIns), inthI (IIns.base (Ins.jmp P.length) :: dlyL (P.length + 1) n) j = some x ->
      Exists fun l => x = IIns.base (Ins.jmp l) := by
    intro j x hj
    cases j with
    | zero => exact ⟨P.length, (Option.some.inj hj).symm⟩
    | succ j =>
      obtain ⟨l, hx, _⟩ := dly_jmp (P.length + 1) n j x hj
      exact ⟨l, hx⟩
  refine ⟨fun pc rr b h => ?_, fun pc rr e z o h => ?_, fun pc kk i e z o h => ?_⟩
  · cases app_some P _ pc _ h with
    | inl hp => exact hok.1 pc rr b hp
    | inr q =>
      obtain ⟨j, hj⟩ := q
      obtain ⟨l, hx⟩ := tail j _ hj
      exact IIns.noConfusion hx (fun e => Ins.noConfusion e)
  · cases app_some P _ pc _ h with
    | inl hp => exact hok.2.1 pc rr e z o hp
    | inr q =>
      obtain ⟨j, hj⟩ := q
      obtain ⟨l, hx⟩ := tail j _ hj
      exact IIns.noConfusion hx (fun e => Ins.noConfusion e)
  · cases app_some P _ pc _ h with
    | inl hp => exact hok.2.2 pc kk i e z o hp
    | inr q =>
      obtain ⟨j, hj⟩ := q
      obtain ⟨l, hx⟩ := tail j _ hj
      exact IIns.noConfusion hx

end Found.Pnp1774

#print axioms Found.Pnp1774.len_app
#print axioms Found.Pnp1774.len_dlyL
#print axioms Found.Pnp1774.len_dly
#print axioms Found.Pnp1774.dly_jmp
#print axioms Found.Pnp1774.ble_mono
#print axioms Found.Pnp1774.and3_mono
#print axioms Found.Pnp1774.okT_mono
#print axioms Found.Pnp1774.app_some
#print axioms Found.Pnp1774.closed_dly
#print axioms Found.Pnp1774.ok_dly

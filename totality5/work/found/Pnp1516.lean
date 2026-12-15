/-
  T330 piece 1516. found/Pnp1516 -- from the clamped end pc to the end pc (route (a)-2, PNP_MAP note
  91 progress 148): a program is closed when every jump target of every instruction is at most its
  length (okT, ClosedP). In a closed program a run that starts at a pc at most the length stays at
  most the length (step_le, run_le), so the clamped end pc mnL pc L of Pnp1506 is the end pc itself
  (mn_eq). pc_item: the per-item pc conjunct of c1_runP (Pnp1515) for a block field jv of width W
  gives the end pc hypothesis with the pc table pcTab of Pnp1502 at the block number binV jv.

  andT, okT, ClosedP; andT_l, andT_r, step_le, run_le, mn_eq, pc_item.
    * okT, ClosedP; run_le, mn_eq, pc_item.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1515

namespace Found.Pnp1516

open Found.Pnp20 (Cfg Ins popTo)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp1237 (istepW irunW outW)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp1502 (pcTab)

theorem andT_l : forall a b : Bool, (a && b) = true -> a = true
  | true, _, _ => rfl
  | false, _, h => h

theorem andT_r : forall a b : Bool, (a && b) = true -> b = true
  | true, _, h => h
  | false, true, _ => rfl
  | false, false, h => h

/-- Every jump target of an instruction is at most L. -/
def okT (L : Nat) : IIns -> Bool
  | .base (.push _ _) => true
  | .base (.pop _ e z o) => Nat.ble e L && (Nat.ble z L && Nat.ble o L)
  | .base (.jmp l) => Nat.ble l L
  | .rdx _ _ e z o => Nat.ble e L && (Nat.ble z L && Nat.ble o L)

/-- A closed program. -/
def ClosedP (P : List IIns) : Prop := forall n ins, inthI P n = some ins -> okT P.length ins = true

theorem step_le (m : Nat) (xs : List (List Bool)) (P : List IIns) (hP : ClosedP P) (c : Cfg)
    (hc : c.pc <= P.length) : (istepW m xs P c).pc <= P.length := by
  cases ei : inthI P c.pc with
  | none =>
    show (Found.Pnp1237.iexecW m xs c (inthI P c.pc)).pc <= P.length
    rw [ei]; exact hc
  | some ins =>
    have hk := hP c.pc ins ei
    have hlt : c.pc < P.length := by
      cases Nat.lt_or_ge c.pc P.length with
      | inl h => exact h
      | inr h => rw [Found.Pnp1306.inth_ge P c.pc h] at ei; exact nomatch ei
    show (Found.Pnp1237.iexecW m xs c (inthI P c.pc)).pc <= P.length
    rw [ei]
    cases ins with
    | base i =>
      cases i with
      | push r b => exact hlt
      | pop r e z o =>
        have he : e <= P.length := Nat.le_of_ble_eq_true (andT_l _ _ hk)
        have hz : z <= P.length := Nat.le_of_ble_eq_true (andT_l _ _ (andT_r _ _ hk))
        have ho : o <= P.length := Nat.le_of_ble_eq_true (andT_r _ _ (andT_r _ _ hk))
        show (popTo c r e z o (c.regs r)).pc <= P.length
        cases c.regs r with
        | nil => exact he
        | cons b t =>
          cases b with
          | false => exact hz
          | true => exact ho
      | jmp l => exact Nat.le_of_ble_eq_true hk
    | rdx k i e z o =>
      have he : e <= P.length := Nat.le_of_ble_eq_true (andT_l _ _ hk)
      have hz : z <= P.length := Nat.le_of_ble_eq_true (andT_l _ _ (andT_r _ _ hk))
      have ho : o <= P.length := Nat.le_of_ble_eq_true (andT_r _ _ (andT_r _ _ hk))
      show (match outW m xs c.regs k i with
        | none => Cfg.mk e c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs).pc <= P.length
      cases outW m xs c.regs k i with
      | none => exact he
      | some b =>
        cases b with
        | false => exact hz
        | true => exact ho

theorem run_le (m : Nat) (xs : List (List Bool)) (P : List IIns) (hP : ClosedP P) :
    forall (n : Nat) (c : Cfg), c.pc <= P.length -> (irunW m xs P n c).pc <= P.length
  | 0, _, hc => hc
  | n + 1, c, hc => run_le m xs P hP n (istepW m xs P c) (step_le m xs P hP c hc)

theorem mn_eq : forall a L : Nat, a <= L -> mnL a L = a
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, L + 1, h => congrArg Nat.succ (mn_eq a L (Nat.le_of_succ_le_succ h))

/-- The per-item pc conjunct gives the end pc as the pc table entry of the block. -/
theorem pc_item (m : Nat) (xs : List (List Bool)) (P : List IIns) (hP : ClosedP P) (b : Nat) (c : Cfg)
    (hc : c.pc <= P.length) (k W : Nat) (ps jv : List Bool) (hl : jv.length = W)
    (h : mnL (irunW m xs P b c).pc P.length = binV (rdL xs k (binV (rA ps jv)) W [])) :
    (irunW m xs P b c).pc = pcTab xs k W ps (binV jv) := by
  rw [mn_eq _ _ (run_le m xs P hP b c hc)] at h
  have f : bitsW W (binV jv) = jv := by rw [<- hl]; exact bitsW_binV jv
  show _ = binV (rdL xs k (binV (rA ps (bitsW W (binV jv)))) W [])
  rw [f]; exact h

end Found.Pnp1516

#print axioms Found.Pnp1516.andT_l
#print axioms Found.Pnp1516.andT_r
#print axioms Found.Pnp1516.step_le
#print axioms Found.Pnp1516.run_le
#print axioms Found.Pnp1516.mn_eq
#print axioms Found.Pnp1516.pc_item

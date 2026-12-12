/-
  T330 piece 1016. found/Pnp1016 -- registers grow by at most one bit per step (route (a)-2, route
  R1, the time count (viii): every instruction pushes at most one bit, so after N steps each
  register is at most N bits longer; with the clear bound of Pnp1014 this bounds every clear that
  follows a stage of N steps without tracking the stage's contents).

  istep_len: one step adds at most one bit to any register. irun_len: N steps add at most N.
  iruns_len: the same for IRuns.
    * upd_len, pop_len, istep_len, irun_len, iruns_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1014

namespace Found.Pnp1016

open Found.Pnp20 (Cfg upd popTo selR)
open Found.Pnp774 (IIns iexec istep irun)
open Found.Pnp799 (IRuns)

theorem upd_len (x : Nat -> List Bool) (r i : Nat) (v : List Bool) (hv : v.length <= (x r).length + 1) :
    (upd x r v i).length <= (x i).length + 1 := by
  cases e : Nat.beq i r with
  | true =>
    have ei : i = r := Nat.eq_of_beq_eq_true e
    show (selR (Nat.beq i r) v (x i)).length <= _
    rw [e, ei]; exact hv
  | false =>
    show (selR (Nat.beq i r) v (x i)).length <= _
    rw [e]; exact Nat.le_succ _

theorem pop_len (c : Cfg) (r e z o i : Nat) : forall l : List Bool, l = c.regs r ->
    ((popTo c r e z o l).regs i).length <= (c.regs i).length + 1
  | [], _ => Nat.le_succ _
  | false :: t, h => upd_len c.regs r i t (by rw [← h]; exact Nat.le_succ_of_le (Nat.le_succ _))
  | true :: t, h => upd_len c.regs r i t (by rw [← h]; exact Nat.le_succ_of_le (Nat.le_succ _))

theorem istep_len (xs : List (List Bool)) (q : List IIns) (c : Cfg) (i : Nat) :
    ((istep xs q c).regs i).length <= (c.regs i).length + 1 := by
  show ((iexec xs c (Found.Pnp774.inthI q c.pc)).regs i).length <= _
  cases Found.Pnp774.inthI q c.pc with
  | none => exact Nat.le_succ _
  | some ins =>
    cases ins with
    | base b =>
      cases b with
      | push r bb => exact upd_len c.regs r i (bb :: c.regs r) (Nat.le_refl _)
      | pop r e z o => exact pop_len c r e z o i (c.regs r) rfl
      | jmp l => exact Nat.le_succ _
    | rdx k j e z o =>
      show ((match Found.Pnp774.strAt xs k (Found.Pnp774.binV (c.regs j)) with
        | none => Cfg.mk e c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs).regs i).length <= _
      cases Found.Pnp774.strAt xs k (Found.Pnp774.binV (c.regs j)) with
      | none => exact Nat.le_succ _
      | some b => cases b with
        | false => exact Nat.le_succ _
        | true => exact Nat.le_succ _

theorem irun_len (xs : List (List Bool)) (q : List IIns) (i : Nat) :
    forall (N : Nat) (c : Cfg), ((irun xs q N c).regs i).length <= (c.regs i).length + N
  | 0, _ => Nat.le_refl _
  | N + 1, c => by
    show ((irun xs q N (istep xs q c)).regs i).length <= _
    refine Nat.le_trans (irun_len xs q i N (istep xs q c)) ?_
    rw [Nat.add_comm N 1, ← Nat.add_assoc]
    exact Nat.add_le_add_right (istep_len xs q c i) N

theorem iruns_len (xs : List (List Bool)) (q : List IIns) (N o o' : Nat) (x y : Nat -> List Bool)
    (h : IRuns xs q N o x o' y) (i : Nat) : (y i).length <= (x i).length + N := by
  rw [← h.2 i]
  exact irun_len xs q i N (Cfg.mk o x)

end Found.Pnp1016

#print axioms Found.Pnp1016.upd_len
#print axioms Found.Pnp1016.pop_len
#print axioms Found.Pnp1016.istep_len
#print axioms Found.Pnp1016.irun_len
#print axioms Found.Pnp1016.iruns_len

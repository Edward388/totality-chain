/-
  T330 piece 903. found/Pnp903 -- closing a program (route (a)-2, route R1: the record loop of
  Pnp885 needs every pc inside the code, Pnp892; any program is turned into a closed one with the
  same registers at every time: labels at or past the end go to a new last place holding a jump to
  itself).

  cap L l is l when l < L and L otherwise. close p relabels every instruction of p with cap |p|
  and appends jmp |p|. It is closed (close_closed). Sim c c' says the pc of c' is cap |p| of the pc
  of c and the registers agree pointwise; one step of p and of close p keeps Sim (sim_step), and so
  do T steps (sim_run).
    * cap, rl, close, Sim; cap_lt, cap_ge, cap_le, cap_lt_succ, inthI_mapApp, inthI_past, inthI_appR,
      len_close, inthI_close_L, inthI_close_past, upd_congr, insOK_rl, inthI_lt_len,
      close_closed, sim_ins, sim_step, sim_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp892
import found.Pnp763
import found.Pnp803

namespace Found.Pnp903

open Found.Pnp20 (Ins Cfg upd selR popTo)
open Found.Pnp774 (IIns inthI istep irun iexec strAt binV)
open Found.Pnp892 (InsOK Closed)

def cap (L l : Nat) : Nat :=
  match Nat.blt l L with
  | true => l
  | false => L

def rl (L : Nat) : IIns -> IIns
  | .base (.push r b) => .base (.push r b)
  | .base (.pop r e z w) => .base (.pop r (cap L e) (cap L z) (cap L w))
  | .base (.jmp l) => .base (.jmp (cap L l))
  | .rdx k i e z w => .rdx k i (cap L e) (cap L z) (cap L w)

def close (p : List IIns) : List IIns := p.map (rl p.length) ++ [.base (.jmp p.length)]

def Sim (L : Nat) (c c' : Cfg) : Prop := c'.pc = cap L c.pc /\ forall i, c'.regs i = c.regs i

theorem cap_lt (L l : Nat) (h : l < L) : cap L l = l := by
  have e : Nat.blt l L = true := Nat.ble_eq_true_of_le h
  unfold cap; rw [e]

theorem cap_ge (L l : Nat) (h : L <= l) : cap L l = L := by
  cases e : Nat.blt l L with
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl l)
  | false => unfold cap; rw [e]

theorem cap_le (L l : Nat) (h : l <= L) : cap L l = l := by
  cases Nat.lt_or_ge l L with
  | inl lt => exact cap_lt L l lt
  | inr ge => rw [cap_ge L l ge]; exact Nat.le_antisymm ge h

theorem cap_lt_succ (L l : Nat) : cap L l < L + 1 := by
  cases Nat.lt_or_ge l L with
  | inl lt => rw [cap_lt L l lt]; exact Nat.lt_succ_of_lt lt
  | inr ge => rw [cap_ge L l ge]; exact Nat.lt_succ_self L

theorem inthI_mapApp (f : IIns -> IIns) (t : List IIns) :
    forall (p : List IIns) (n : Nat) (ins : IIns), inthI p n = some ins -> inthI (p.map f ++ t) n = some (f ins)
  | [], _, _, h => by cases h
  | i :: _, 0, ins, h => by
    have e : i = ins := Option.some.inj h
    rw [← e]; rfl
  | _ :: p, n + 1, ins, h => inthI_mapApp f t p n ins h

theorem inthI_past : forall (p : List IIns) (n : Nat), p.length <= n -> inthI p n = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, n + 1, h => inthI_past p n (Nat.le_of_succ_le_succ h)

theorem inthI_appR (t : List IIns) : forall (p : List IIns), inthI (p ++ t) p.length = inthI t 0
  | [] => rfl
  | _ :: p => inthI_appR t p

theorem len_close (p : List IIns) : (close p).length = p.length + 1 := by
  unfold close
  rw [Found.Pnp763.len_app', Found.Pnp803.len_map'']
  rfl

theorem inthI_close_L (p : List IIns) : inthI (close p) p.length = some (.base (.jmp p.length)) := by
  unfold close
  have e := inthI_appR [IIns.base (.jmp p.length)] (p.map (rl p.length))
  rw [Found.Pnp803.len_map''] at e
  exact e

theorem inthI_close_past (p : List IIns) (n : Nat) (h : p.length < n) : inthI (close p) n = none :=
  inthI_past (close p) n (by rw [len_close]; exact h)

theorem upd_congr (x x' : Nat -> List Bool) (hx : forall i, x' i = x i) (r : Nat) (v : List Bool) (i : Nat) :
    upd x' r v i = upd x r v i := by
  show selR (Nat.beq i r) v (x' i) = selR (Nat.beq i r) v (x i)
  rw [hx i]

theorem insOK_rl (L n : Nat) (hn : n < L) : forall ins : IIns, InsOK (L + 1) n (rl L ins)
  | .base (.push _ _) => Nat.succ_lt_succ hn
  | .base (.pop _ e z w) => ⟨cap_lt_succ L e, cap_lt_succ L z, cap_lt_succ L w⟩
  | .base (.jmp l) => cap_lt_succ L l
  | .rdx _ _ e z w => ⟨cap_lt_succ L e, cap_lt_succ L z, cap_lt_succ L w⟩

theorem inthI_lt_len : forall (p : List IIns) (n : Nat) (ins : IIns), inthI p n = some ins -> n < p.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: p, n + 1, ins, h => Nat.succ_lt_succ (inthI_lt_len p n ins h)

theorem close_closed (p : List IIns) : Closed (close p) := by
  intro n ins h
  rw [len_close]
  cases Nat.lt_or_ge n p.length with
  | inl lt =>
    obtain ⟨i0, hi0⟩ := Found.Pnp892.inthI_lt p n lt
    have e := inthI_mapApp (rl p.length) [IIns.base (.jmp p.length)] p n i0 hi0
    have e2 : inthI (close p) n = some (rl p.length i0) := e
    rw [e2] at h
    rw [← Option.some.inj h]
    exact insOK_rl p.length n lt i0
  | inr ge =>
    cases Nat.lt_or_ge p.length n with
    | inl gt => rw [inthI_close_past p n gt] at h; cases h
    | inr le =>
      have e : n = p.length := Nat.le_antisymm le ge
      rw [e, inthI_close_L] at h
      rw [e, ← Option.some.inj h]
      exact Nat.lt_succ_self _

theorem sim_ins (xs : List (List Bool)) (L : Nat) (c c' : Cfg) (hpc : c'.pc = c.pc) (hl : c.pc < L)
    (hr : forall i, c'.regs i = c.regs i) :
    forall ins : IIns, Sim L (iexec xs c (some ins)) (iexec xs c' (some (rl L ins)))
  | .base (.push r b) => by
    refine ⟨?_, fun i => ?_⟩
    · show c'.pc + 1 = cap L (c.pc + 1)
      rw [hpc, cap_le L _ hl]
    · show upd c'.regs r (b :: c'.regs r) i = upd c.regs r (b :: c.regs r) i
      rw [hr r]; exact upd_congr _ _ hr r _ i
  | .base (.pop r e z w) => by
    show Sim L (popTo c r e z w (c.regs r)) (popTo c' r (cap L e) (cap L z) (cap L w) (c'.regs r))
    rw [hr r]
    cases c.regs r with
    | nil => exact ⟨rfl, hr⟩
    | cons b t =>
      cases b with
      | false => exact ⟨rfl, fun i => upd_congr _ _ hr r t i⟩
      | true => exact ⟨rfl, fun i => upd_congr _ _ hr r t i⟩
  | .base (.jmp l) => ⟨rfl, hr⟩
  | .rdx k i e z w => by
    show Sim L (match strAt xs k (binV (c.regs i)) with
        | none => Cfg.mk e c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk w c.regs)
      (match strAt xs k (binV (c'.regs i)) with
        | none => Cfg.mk (cap L e) c'.regs
        | some false => Cfg.mk (cap L z) c'.regs
        | some true => Cfg.mk (cap L w) c'.regs)
    rw [hr i]
    cases strAt xs k (binV (c.regs i)) with
    | none => exact ⟨rfl, hr⟩
    | some v => cases v with
      | false => exact ⟨rfl, hr⟩
      | true => exact ⟨rfl, hr⟩

theorem sim_step (xs : List (List Bool)) (p : List IIns) (c c' : Cfg) (h : Sim p.length c c') :
    Sim p.length (istep xs p c) (istep xs (close p) c') := by
  cases Nat.lt_or_ge c.pc p.length with
  | inl lt =>
    have hpc : c'.pc = c.pc := h.1.trans (cap_lt _ _ lt)
    obtain ⟨ins, hi⟩ := Found.Pnp892.inthI_lt p c.pc lt
    have e2 : inthI (close p) c.pc = some (rl p.length ins) :=
      inthI_mapApp (rl p.length) [IIns.base (.jmp p.length)] p c.pc ins hi
    show Sim p.length (iexec xs c (inthI p c.pc)) (iexec xs c' (inthI (close p) c'.pc))
    rw [hi, hpc, e2]
    exact sim_ins xs p.length c c' hpc lt h.2 ins
  | inr ge =>
    have hpc : c'.pc = p.length := h.1.trans (cap_ge _ _ ge)
    show Sim p.length (iexec xs c (inthI p c.pc)) (iexec xs c' (inthI (close p) c'.pc))
    rw [inthI_past p c.pc ge, hpc, inthI_close_L]
    exact ⟨(cap_ge _ _ ge).symm, h.2⟩

theorem sim_run (xs : List (List Bool)) (p : List IIns) :
    forall (T : Nat) (c c' : Cfg), Sim p.length c c' -> Sim p.length (irun xs p T c) (irun xs (close p) T c')
  | 0, _, _, h => h
  | T + 1, c, c', h => sim_run xs p T _ _ (sim_step xs p c c' h)

end Found.Pnp903

#print axioms Found.Pnp903.cap_lt
#print axioms Found.Pnp903.cap_ge
#print axioms Found.Pnp903.cap_le
#print axioms Found.Pnp903.cap_lt_succ
#print axioms Found.Pnp903.inthI_mapApp
#print axioms Found.Pnp903.inthI_past
#print axioms Found.Pnp903.inthI_appR
#print axioms Found.Pnp903.len_close
#print axioms Found.Pnp903.inthI_close_L
#print axioms Found.Pnp903.inthI_close_past
#print axioms Found.Pnp903.upd_congr
#print axioms Found.Pnp903.insOK_rl
#print axioms Found.Pnp903.inthI_lt_len
#print axioms Found.Pnp903.close_closed
#print axioms Found.Pnp903.sim_ins
#print axioms Found.Pnp903.sim_step
#print axioms Found.Pnp903.sim_run

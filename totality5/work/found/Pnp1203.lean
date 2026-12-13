/-
  T330 piece 1203. found/Pnp1203 -- runs of the clocked program (route (a)-2, PNP_MAP note 91
  progress 17, step (iv), clock C2): while the clock holds at least N bits, N steps of q correspond
  to 2N steps of the clocked program (clk_agree); and from any corresponding start with a clock of
  m bits the clocked program is past its end after 2m + 1 steps, whatever q does (clk_bound). So a
  clocked program halts within a bound set by its clock on every input, and agrees with q on every
  input where q halts before the clock runs out).

  none_ge, halt_stay, clk_agree, bnd_none, bnd_empty, clk_bound.
    * none_ge, halt_stay, clk_agree, bnd_none, bnd_empty, clk_bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1202
import found.Pnp778
import found.Pnp799
import lib.Semi

namespace Found.Pnp1203

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI istep irun)
open Found.Pnp1202 (clk ClkAt Corr AvoidP corr_step clk_empty clk_halt len_clk)

theorem none_ge : forall (q : List IIns) (n : Nat), inthI q n = none -> q.length <= n
  | [], n, _ => Nat.zero_le n
  | _ :: _, 0, h => nomatch h
  | _ :: p, n + 1, h => Nat.succ_le_succ (none_ge p n h)

/-- A configuration past the end of the program does not move. -/
theorem halt_stay (xs : List (List Bool)) (p : List IIns) (c : Cfg) (h : p.length <= c.pc) :
    forall n, irun xs p n c = c
  | 0 => rfl
  | n + 1 => by
    show irun xs p n (istep xs p c) = c
    have e : istep xs p c = c := by
      show Found.Pnp774.iexec xs c (inthI p c.pc) = c
      rw [Found.Pnp778.inthI_none p c.pc h]
      rfl
    rw [e]
    exact halt_stay xs p c h n

section
variable (xs : List (List Bool)) (W : List IIns) (w C : Nat) (q : List IIns) (X : Nat -> Bool) (hXC : X C = true)

include hXC in
theorem clk_agree (E : Nat) (hW : ClkAt W w C E q) (hA : AvoidP X q) :
    forall (N : Nat) (c d : Cfg), Corr X w c d -> N <= (d.regs C).length ->
      Corr X w (irun xs q N c) (irun xs W (N + N) d)
  | 0, _, _, hc, _ => hc
  | N + 1, c, d, hc, hN => by
    have e : (N + 1) + (N + 1) = 1 + 1 + (N + N) := by lib_nat
    rw [e, Found.Pnp799.irun_add' xs W (1 + 1) (N + N) d]
    cases hi : inthI q c.pc with
    | none =>
      have hs : istep xs q c = c := by
        show Found.Pnp774.iexec xs c (inthI q c.pc) = c
        rw [hi]; rfl
      have hd : istep xs W d = d := clk_halt xs W w C E q hW X c d hc hi
      show Corr X w (irun xs q N (istep xs q c)) (irun xs W (N + N) (istep xs W (istep xs W d)))
      rw [hs, hd, hd]
      exact clk_agree E hW hA N c d hc (Nat.le_trans (Nat.le_succ N) hN)
    | some i =>
      cases hC : d.regs C with
      | nil => rw [hC] at hN; exact absurd hN (Nat.not_succ_le_zero N)
      | cons b t =>
        have k := corr_step xs W w C E q hW X hXC hA c d hc i hi b t hC
        show Corr X w (irun xs q N (istep xs q c)) (irun xs W (N + N) (istep xs W (istep xs W d)))
        refine clk_agree E hW hA N _ _ k.1 ?_
        rw [k.2]
        rw [hC] at hN
        exact Nat.le_of_succ_le_succ hN

theorem bnd_none (hL : W.length = w + q.length + q.length) (m : Nat) (c d : Cfg)
    (hc : Corr X w c d) (hi : inthI q c.pc = none) : W.length <= (irun xs W m d).pc := by
  have hge : W.length <= d.pc := by
    rw [hc.1, hL, Nat.add_assoc, Nat.add_assoc]; have g := none_ge q c.pc hi
    exact Nat.add_le_add_left (Nat.add_le_add g g) w
  rw [halt_stay xs W d hge]
  exact hge

theorem bnd_empty (hW : ClkAt W w C W.length q) (m : Nat) (c d : Cfg) (hc : Corr X w c d)
    (i : IIns) (hi : inthI q c.pc = some i) (hC : d.regs C = []) :
    W.length <= (irun xs W (m + m + 1) d).pc := by
  have hE := clk_empty xs W w C W.length q hW X c d hc i hi hC
  have e : m + m + 1 = 1 + (m + m) := Nat.add_comm _ _
  rw [e, Found.Pnp799.irun_add' xs W 1 (m + m) d]
  show W.length <= (irun xs W (m + m) (istep xs W d)).pc
  rw [halt_stay xs W (istep xs W d) (by rw [hE]; exact Nat.le_refl _)]
  rw [hE]; exact Nat.le_refl _

include hXC in
theorem clk_bound (hW : ClkAt W w C W.length q) (hL : W.length = w + q.length + q.length) (hA : AvoidP X q) :
    forall (m : Nat) (c d : Cfg), Corr X w c d -> (d.regs C).length = m -> W.length <= (irun xs W (m + m + 1) d).pc
  | 0, c, d, hc, hm => by
    cases hi : inthI q c.pc with
    | none => exact bnd_none xs W w q X hL _ c d hc hi
    | some i =>
      cases hC : d.regs C with
      | nil => exact bnd_empty xs W w C q X hW 0 c d hc i hi hC
      | cons b t => rw [hC] at hm; exact Nat.noConfusion hm
  | m' + 1, c, d, hc, hm => by
    cases hi : inthI q c.pc with
    | none => exact bnd_none xs W w q X hL _ c d hc hi
    | some i =>
      cases hC : d.regs C with
      | nil => exact bnd_empty xs W w C q X hW (m' + 1) c d hc i hi hC
      | cons b t =>
        rw [hC] at hm
        have k := corr_step xs W w C W.length q hW X hXC hA c d hc i hi b t hC
        have e : (m' + 1) + (m' + 1) + 1 = 1 + 1 + (m' + m' + 1) := by lib_nat
        rw [e, Found.Pnp799.irun_add' xs W (1 + 1) (m' + m' + 1) d]
        have hl : t.length = m' := Nat.noConfusion hm (fun h => h)
        exact clk_bound hW hL hA m' _ _ k.1 (by show ((istep xs W (istep xs W d)).regs C).length = m'; rw [k.2]; exact hl)

end

end Found.Pnp1203

#print axioms Found.Pnp1203.none_ge
#print axioms Found.Pnp1203.halt_stay
#print axioms Found.Pnp1203.clk_agree
#print axioms Found.Pnp1203.bnd_none
#print axioms Found.Pnp1203.bnd_empty
#print axioms Found.Pnp1203.clk_bound

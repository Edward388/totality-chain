/-
  T330 piece 1202. found/Pnp1202 -- the clocked program (route (a)-2, PNP_MAP note 91 progress 17,
  step (iv), clock C1): every instruction of q is preceded by a pop of a clock register C that is
  not used by q, which jumps to the end E when the clock is empty; the program sits after a prefix of
  length w and jump targets t go to w + 2t. A configuration c of q and a configuration d of the clocked
  program correspond when d.pc = w + 2 c.pc and
  the two agree outside C. One step of q is two steps of the clocked program that use up one bit of
  the clock; an empty clock sends the clocked program to E).

  rlI, clk, ClkAt, Avoid, AvoidP, Corr, len_clk, inth_clk, inth_app, clkAt_app, agree_upd, step1, corr_step, clk_empty, clk_halt.
    * rlI, clk, ClkAt, Avoid, AvoidP, Corr; len_clk, inth_clk, inth_app, clkAt_app, agree_upd, corr_step, clk_empty, clk_halt.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp774
import found.Owf72
import found.Pnp831
import lib.Semi

namespace Found.Pnp1202

open Found.Pnp20 (Ins Cfg upd upd_same upd_other exec popTo)
open Found.Pnp774 (IIns inthI iexec istep strAt binV)

/-- Jump targets t moved to w + t + t. -/
def rlI (w : Nat) : IIns -> IIns
  | .base (.push r b) => .base (.push r b)
  | .base (.pop r e z o) => .base (.pop r (w + e + e) (w + z + z) (w + o + o))
  | .base (.jmp l) => .base (.jmp (w + l + l))
  | .rdx k i e z o => .rdx k i (w + e + e) (w + z + z) (w + o + o)

/-- The clocked program placed at w, from instruction k of q on: a clock pop before every instruction. -/
def clk (C E w : Nat) : Nat -> List IIns -> List IIns
  | _, [] => []
  | k, i :: p => .base (.pop C E (w + k + k + 1) (w + k + k + 1)) :: rlI w i :: clk C E w (k + 1) p

/-- W holds the clocked program of q at w. -/
structure ClkAt (W : List IIns) (w C E : Nat) (q : List IIns) : Prop where
  none : forall n, inthI q n = none -> inthI W (w + n + n) = none
  some : forall n i, inthI q n = some i ->
    inthI W (w + n + n) = some (.base (.pop C E (w + n + n + 1) (w + n + n + 1))) /\ inthI W (w + n + n + 1) = some (rlI w i)

/-- The instruction touches no register of the set X (X r = true: kept for the clock and the prefix). -/
def Avoid (X : Nat -> Bool) : IIns -> Prop
  | .base (.push r _) => X r = false
  | .base (.pop r _ _ _) => X r = false
  | .base (.jmp _) => True
  | .rdx _ i _ _ _ => X i = false

def AvoidP (X : Nat -> Bool) (q : List IIns) : Prop := forall n i, inthI q n = some i -> Avoid X i

/-- Configurations of q and of the clocked program that correspond: they agree outside X. -/
def Corr (X : Nat -> Bool) (w : Nat) (c d : Cfg) : Prop := d.pc = w + c.pc + c.pc /\ forall r, X r = false -> d.regs r = c.regs r

theorem xneq (X : Nat -> Bool) (C r : Nat) (hC : X C = true) (hr : X r = false) : Nat.beq r C = false := by
  cases h : Nat.beq r C with
  | false => rfl
  | true =>
    have e : r = C := Nat.eq_of_beq_eq_true h
    rw [e, hC] at hr
    exact Bool.noConfusion hr

theorem e_pc (n : Nat) : n + n + 1 + 1 = (n + 1) + (n + 1) := by
  rw [Nat.add_assoc n 1 (n + 1), Nat.add_comm 1 (n + 1), Nat.add_assoc n n 1, Nat.add_assoc]

theorem len_clk (C E w : Nat) : forall (k : Nat) (q : List IIns), (clk C E w k q).length = q.length + q.length
  | _, [] => rfl
  | k, _ :: p => by
    show (clk C E w (k + 1) p).length + 1 + 1 = (p.length + 1) + (p.length + 1)
    rw [len_clk C E w (k + 1) p]
    exact e_pc p.length

theorem e_wk (w k n : Nat) : w + (k + (n + 1)) + (k + (n + 1)) = w + ((k + 1) + n) + ((k + 1) + n) := by lib_nat

theorem inth_clk (C E w : Nat) : forall (q : List IIns) (k n : Nat),
    (inthI q n = none -> inthI (clk C E w k q) (n + n) = none) /\
    (forall i, inthI q n = some i ->
      inthI (clk C E w k q) (n + n) = some (.base (.pop C E (w + (k + n) + (k + n) + 1) (w + (k + n) + (k + n) + 1))) /\
      inthI (clk C E w k q) (n + n + 1) = some (rlI w i))
  | [], _, _ => ⟨fun _ => rfl, fun _ h => (nomatch h)⟩
  | i :: p, k, 0 => ⟨(fun h => nomatch h), fun j h => by
      cases h
      exact ⟨rfl, rfl⟩⟩
  | i :: p, k, n + 1 => by
    have e1 : (n + 1) + (n + 1) = (n + n + 1) + 1 := (e_pc n).symm
    have ih := inth_clk C E w p (k + 1) n
    refine ⟨fun h => ?_, fun j h => ?_⟩
    · rw [e1]; exact ih.1 h
    · rw [e1, e_wk w k n]
      exact ih.2 j h

theorem inth_app : forall (pre t : List IIns) (n : Nat), inthI (pre ++ t) (pre.length + n) = inthI t n
  | [], t, n => by
    show inthI t (0 + n) = inthI t n
    rw [Nat.zero_add]
  | _ :: pre, t, n => by
    show inthI (_ :: (pre ++ t)) (pre.length + 1 + n) = inthI t n
    rw [Nat.add_right_comm pre.length 1 n]
    exact inth_app pre t n

/-- A prefix of length w followed by the clocked program of q placed at w. -/
theorem e_i1 (w n : Nat) : w + n + n = w + (n + n) := by lib_nat

theorem e_i2 (w n : Nat) : w + n + n + 1 = w + (n + n + 1) := by lib_nat

theorem clkAt_app (pre q : List IIns) (C E : Nat) : ClkAt (pre ++ clk C E pre.length 0 q) pre.length C E q :=
  ⟨fun n h => by
    have k := (inth_clk C E pre.length q 0 n).1 h
    rw [e_i1, inth_app]; exact k,
   fun n i h => by
    have k := (inth_clk C E pre.length q 0 n).2 i h
    rw [Nat.zero_add] at k
    refine ⟨?_, ?_⟩
    · exact (congrArg (inthI _) (e_i1 pre.length n)).trans ((inth_app pre _ (n + n)).trans k.1)
    · exact (congrArg (inthI _) (e_i2 pre.length n)).trans ((inth_app pre _ (n + n + 1)).trans k.2)⟩

theorem agree_upd (X : Nat -> Bool) (c d : Nat -> List Bool) (h : forall r, X r = false -> d r = c r)
    (s : Nat) (v : List Bool) : forall r, X r = false -> upd d s v r = upd c s v r := by
  intro r hr
  show Found.Pnp20.selR (Nat.beq r s) v (d r) = Found.Pnp20.selR (Nat.beq r s) v (c r)
  cases Nat.beq r s with
  | true => rfl
  | false => exact h r hr

theorem agree_updC (X : Nat -> Bool) (C : Nat) (hXC : X C = true) (c d : Nat -> List Bool) (h : forall r, X r = false -> d r = c r)
    (v : List Bool) : forall r, X r = false -> upd d C v r = c r := by
  intro r hr
  rw [upd_other d C r v (xneq X C r hXC hr)]
  exact h r hr

theorem e_pc2 (w n : Nat) : w + n + n + 1 + 1 = w + (n + 1) + (n + 1) := by lib_nat

section
variable (xs : List (List Bool)) (W : List IIns) (w C E : Nat) (q : List IIns) (hW : ClkAt W w C E q)
  (X : Nat -> Bool) (hXC : X C = true)

include hW in
/-- The clock pop: one bit of the clock is used and the run goes on at the instruction. -/
theorem step1 (c d : Cfg) (hc : Corr X w c d)
    (i : IIns) (hi : inthI q c.pc = some i) (b : Bool) (t : List Bool) (hC : d.regs C = b :: t) :
    istep xs W d = Cfg.mk (w + c.pc + c.pc + 1) (upd d.regs C t) := by
  show iexec xs d (inthI W d.pc) = _
  rw [hc.1, (hW.some c.pc i hi).1]
  show popTo d C E _ _ (d.regs C) = _
  rw [hC]
  cases b <;> rfl

include hW hXC in
/-- One step of q is two steps of the clocked program, with one clock bit used. -/
theorem corr_step (hA : AvoidP X q) (c d : Cfg) (hc : Corr X w c d)
    (i : IIns) (hi : inthI q c.pc = some i) (b : Bool) (t : List Bool) (hC : d.regs C = b :: t) :
    Corr X w (istep xs q c) (istep xs W (istep xs W d)) /\ (istep xs W (istep xs W d)).regs C = t := by
  rw [step1 xs W w C E q hW X c d hc i hi b t hC]
  have R : forall r, X r = false -> upd d.regs C t r = c.regs r := agree_updC X C hXC c.regs d.regs hc.2 t
  have hav := hA c.pc i hi
  have h2 : istep xs W (Cfg.mk (w + c.pc + c.pc + 1) (upd d.regs C t)) =
      iexec xs (Cfg.mk (w + c.pc + c.pc + 1) (upd d.regs C t)) (some (rlI w i)) := by
    show iexec xs _ (inthI W (w + c.pc + c.pc + 1)) = _
    rw [(hW.some c.pc i hi).2]
  have h1 : istep xs q c = iexec xs c (some i) := by
    show iexec xs c (inthI q c.pc) = _
    rw [hi]
  rw [h2, h1]
  match i, hav with
  | .base (.push r bb), hav =>
    have hr : upd d.regs C t r = c.regs r := R r hav
    refine ⟨⟨e_pc2 w c.pc, fun r' hr' => ?_⟩, ?_⟩
    · show upd (upd d.regs C t) r (bb :: upd d.regs C t r) r' = upd c.regs r (bb :: c.regs r) r'
      rw [hr]
      exact agree_upd X c.regs (upd d.regs C t) R r (bb :: c.regs r) r' hr'
    · show upd (upd d.regs C t) r (bb :: upd d.regs C t r) C = t
      rw [upd_other _ r C _ (Found.Pnp831.beq_symm r C (xneq X C r hXC hav)), upd_same]
  | .base (.pop r e z o), hav =>
    have hr : upd d.regs C t r = c.regs r := R r hav
    have hC2 : Nat.beq C r = false := Found.Pnp831.beq_symm r C (xneq X C r hXC hav)
    show Corr X w (popTo c r e z o (c.regs r)) (popTo (Cfg.mk _ (upd d.regs C t)) r (w + e + e) (w + z + z) (w + o + o) (upd d.regs C t r)) /\
      (popTo (Cfg.mk _ (upd d.regs C t)) r (w + e + e) (w + z + z) (w + o + o) (upd d.regs C t r)).regs C = t
    rw [hr]
    cases hcr : c.regs r with
    | nil => exact ⟨⟨rfl, R⟩, upd_same d.regs C t⟩
    | cons bt tt =>
      cases bt with
      | false =>
        refine ⟨⟨rfl, agree_upd X c.regs (upd d.regs C t) R r tt⟩, ?_⟩
        show upd (upd d.regs C t) r tt C = t
        rw [upd_other _ r C _ hC2, upd_same]
      | true =>
        refine ⟨⟨rfl, agree_upd X c.regs (upd d.regs C t) R r tt⟩, ?_⟩
        show upd (upd d.regs C t) r tt C = t
        rw [upd_other _ r C _ hC2, upd_same]
  | .base (.jmp l), _ => exact ⟨⟨rfl, R⟩, upd_same d.regs C t⟩
  | .rdx k ix e z o, hav =>
    have hr : upd d.regs C t ix = c.regs ix := R ix hav
    show Corr X w (match strAt xs k (binV (c.regs ix)) with
        | none => Cfg.mk e c.regs | some false => Cfg.mk z c.regs | some true => Cfg.mk o c.regs)
      (match strAt xs k (binV (upd d.regs C t ix)) with
        | none => Cfg.mk (w + e + e) (upd d.regs C t) | some false => Cfg.mk (w + z + z) (upd d.regs C t)
        | some true => Cfg.mk (w + o + o) (upd d.regs C t)) /\
      (match strAt xs k (binV (upd d.regs C t ix)) with
        | none => Cfg.mk (w + e + e) (upd d.regs C t) | some false => Cfg.mk (w + z + z) (upd d.regs C t)
        | some true => Cfg.mk (w + o + o) (upd d.regs C t)).regs C = t
    rw [hr]
    cases strAt xs k (binV (c.regs ix)) with
    | none => exact ⟨⟨rfl, R⟩, upd_same d.regs C t⟩
    | some bb => cases bb with
      | false => exact ⟨⟨rfl, R⟩, upd_same d.regs C t⟩
      | true => exact ⟨⟨rfl, R⟩, upd_same d.regs C t⟩

include hW in
/-- An empty clock ends the clocked program at E. -/
theorem clk_empty (c d : Cfg) (hc : Corr X w c d)
    (i : IIns) (hi : inthI q c.pc = some i) (hC : d.regs C = []) : (istep xs W d).pc = E := by
  show (iexec xs d (inthI W d.pc)).pc = E
  rw [hc.1, (hW.some c.pc i hi).1]
  show (popTo d C E _ _ (d.regs C)).pc = E
  rw [hC]
  rfl

include hW in
/-- A halted q: the clocked program is past its end too and does not move. -/
theorem clk_halt (c d : Cfg) (hc : Corr X w c d) (hi : inthI q c.pc = none) : istep xs W d = d := by
  show iexec xs d (inthI W d.pc) = d
  rw [hc.1, hW.none c.pc hi]
  rfl

end

end Found.Pnp1202

#print axioms Found.Pnp1202.xneq
#print axioms Found.Pnp1202.e_pc
#print axioms Found.Pnp1202.len_clk
#print axioms Found.Pnp1202.e_wk
#print axioms Found.Pnp1202.inth_clk
#print axioms Found.Pnp1202.inth_app
#print axioms Found.Pnp1202.e_i1
#print axioms Found.Pnp1202.e_i2
#print axioms Found.Pnp1202.clkAt_app
#print axioms Found.Pnp1202.agree_upd
#print axioms Found.Pnp1202.agree_updC
#print axioms Found.Pnp1202.e_pc2
#print axioms Found.Pnp1202.step1
#print axioms Found.Pnp1202.corr_step
#print axioms Found.Pnp1202.clk_empty
#print axioms Found.Pnp1202.clk_halt

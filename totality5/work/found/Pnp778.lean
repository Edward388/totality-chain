/-
  T330 piece 778. found/Pnp778 -- runs of indexed programs and the guess-bounded classes (route
  (a)-2, step (ix-1): Santhanam's Sigma_2-TIGU and Pi_2-TIGU on the indexed model of Pnp774).

  irun composes (irun_add) and a run stops changing once the pc leaves the program (irun_halt).
  IDec p T V: started with empty registers on the strings [x, y, z] (input, counted guess, last
  phase guess), all read only through rdx, p halts with V x y z in register 16 within T |x| steps.
  The time bound does not depend on |y| or |z|, so a branch may run in fewer steps than |x|.
  ISig2 T G L: x is in L iff some y with |y| <= G |x| makes V x y z true for every z (the last
  phase, whose guesses are not counted, ranges over all z). IPi2 is the dual. These are the classes S and Pi_2-TIGU of
  Pnp776.
    * irun_add, inthI_none, irun_halt; emp, IDec, ISig2, IPi2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp774
import found.Owf4

namespace Found.Pnp778

open Found.Pnp20 (Cfg)
open Found.Owf4 (outBit)
open Found.Pnp774 (IIns inthI iexec istep irun)

theorem irun_add (x : List (List Bool)) (p : List IIns) : forall (m n : Nat) (c : Cfg),
    irun x p (m + n) c = irun x p n (irun x p m c)
  | 0, n, c => by rw [Nat.zero_add]; rfl
  | m + 1, n, c => by
    rw [Nat.add_right_comm m 1 n]
    exact irun_add x p m n (istep x p c)

theorem inthI_none : forall (p : List IIns) (n : Nat), p.length <= n -> inthI p n = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: p, n + 1, h => inthI_none p n (Nat.le_of_succ_le_succ h)

/-- Once the pc leaves the program the configuration stays. -/
theorem irun_halt (x : List (List Bool)) (p : List IIns) : forall (n : Nat) (c : Cfg), p.length <= c.pc ->
    irun x p n c = c
  | 0, _, _ => rfl
  | n + 1, c, h => by
    show irun x p n (iexec x c (inthI p c.pc)) = c
    rw [inthI_none p c.pc h]
    exact irun_halt x p n c h

/-- The empty registers. -/
def emp : Nat -> List Bool := fun _ => []

/-- p decides V x y z within T |x| steps, reading x, y, z by rdx. -/
def IDec (p : List IIns) (T : Nat -> Nat) (V : List Bool -> List Bool -> List Bool -> Bool) : Prop :=
  forall x y z : List Bool, Exists fun N => N <= T x.length /\
    p.length <= (irun [x, y, z] p N (Cfg.mk 0 emp)).pc /\
    outBit ((irun [x, y, z] p N (Cfg.mk 0 emp)).regs 16) = V x y z

/-- Sigma_2 with time T and G guesses before the last phase. -/
def ISig2 (T G : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun p : List IIns => Exists fun V : List Bool -> List Bool -> List Bool -> Bool => IDec p T V /\
    forall x, L x = true <-> Exists fun y : List Bool => y.length <= G x.length /\
      forall z : List Bool, V x y z = true

/-- Pi_2 with time T and G guesses before the last phase. -/
def IPi2 (T G : Nat -> Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun p : List IIns => Exists fun V : List Bool -> List Bool -> List Bool -> Bool => IDec p T V /\
    forall x, L x = true <-> forall y : List Bool, y.length <= G x.length ->
      Exists fun z : List Bool => V x y z = true

end Found.Pnp778

#print axioms Found.Pnp778.irun_add
#print axioms Found.Pnp778.inthI_none
#print axioms Found.Pnp778.irun_halt

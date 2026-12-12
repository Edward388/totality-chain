/-
  T330 piece 774. found/Pnp774 -- register machines with indexed input (route (a)-2, step (ix-1):
  the machine model of Santhanam's guess-bounded classes, where a branch may run in time below the
  input length).

  An indexed program reads a list of strings xs (the input and the guesses) only through one more
  instruction, rdx k i e z o: read the bit of string k at the position written in binary (least
  significant bit on top) in register i, and jump to e if the position (or k) is past the end, to
  z if the bit is 0 and to o if it is 1; one step. The strings are not in registers. A program
  without rdx runs exactly as the plain machine (irun_base); reading needs only the bits of the
  index (binV).
    * binV, bitAt, strAt, IIns, inthI, iexec, istep, irun; inthI_base, istep_base, irun_base.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20

namespace Found.Pnp774

open Found.Pnp20 (Ins Cfg exec nthI step run)

/-- The number written in binary, least significant bit first. -/
def binV : List Bool -> Nat
  | [] => 0
  | false :: t => 2 * binV t
  | true :: t => 2 * binV t + 1

/-- The bit at a position (none past the end). -/
def bitAt : List Bool -> Nat -> Option Bool
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: x, i + 1 => bitAt x i

/-- The bit of string k at a position (none past the end). -/
def strAt : List (List Bool) -> Nat -> Nat -> Option Bool
  | [], _, _ => none
  | x :: _, 0, i => bitAt x i
  | _ :: xs, k + 1, i => strAt xs k i

inductive IIns where
  | base : Ins -> IIns
  | rdx : Nat -> Nat -> Nat -> Nat -> Nat -> IIns   -- string, index register, past the end, if 0, if 1

def inthI : List IIns -> Nat -> Option IIns
  | [], _ => none
  | i :: _, 0 => some i
  | _ :: p, n + 1 => inthI p n

def iexec (xs : List (List Bool)) (c : Cfg) : Option IIns -> Cfg
  | none => c
  | some (.base ins) => exec c (some ins)
  | some (.rdx k i e z o) => match strAt xs k (binV (c.regs i)) with
    | none => Cfg.mk e c.regs
    | some false => Cfg.mk z c.regs
    | some true => Cfg.mk o c.regs

def istep (xs : List (List Bool)) (p : List IIns) (c : Cfg) : Cfg := iexec xs c (inthI p c.pc)

def irun (xs : List (List Bool)) (p : List IIns) : Nat -> Cfg -> Cfg
  | 0, c => c
  | n + 1, c => irun xs p n (istep xs p c)

theorem inthI_base : forall (p : List Ins) (n : Nat),
    inthI (p.map IIns.base) n = match nthI p n with
      | none => none
      | some ins => some (IIns.base ins)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: p, n + 1 => inthI_base p n

theorem istep_base (xs : List (List Bool)) (p : List Ins) (c : Cfg) : istep xs (p.map IIns.base) c = step p c := by
  show iexec xs c (inthI (p.map IIns.base) c.pc) = exec c (nthI p c.pc)
  rw [inthI_base]
  cases nthI p c.pc with
  | none => rfl
  | some ins => rfl

/-- A program without reads runs as the plain machine. -/
theorem irun_base (xs : List (List Bool)) (p : List Ins) : forall (n : Nat) (c : Cfg),
    irun xs (p.map IIns.base) n c = run p n c
  | 0, _ => rfl
  | n + 1, c => by
    show irun xs (p.map IIns.base) n (istep xs (p.map IIns.base) c) = run p n (step p c)
    rw [istep_base]
    exact irun_base xs p n (step p c)

end Found.Pnp774

#print axioms Found.Pnp774.inthI_base
#print axioms Found.Pnp774.istep_base
#print axioms Found.Pnp774.irun_base

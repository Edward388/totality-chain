/-
  T330 piece 817. found/Pnp817 -- every program has a pc bound (route (a)-2, route R1: the width w
  of the pc field of the log records, computed from the program).

  tgS sums the jump targets of an instruction; sumT p sums them over the program. An instruction
  at pc has pc below the program length (inth_lt) and targets at most sumT p (tg_le). So
  wOf p c0 = |p| + sumT p + c0.pc is a pc bound (pcbound_wOf): the start pc is at most wOf, and
  the next pc of any pc at most wOf is at most wOf. With Pnp816, acceptance of every program is a
  quantifier over strings of length (T + 1) (wOf + 2).
    * tgS, sumT, wOf; inth_lt, tg_le, le3a, le3b, le3c, next_le, pcbound_wOf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp816

namespace Found.Pnp817

open Found.Pnp20 (Ins Cfg)
open Found.Pnp774 (IIns inthI)
open Found.Pnp786 (nextPc)
open Found.Pnp816 (PcBound)

def tgS : IIns -> Nat
  | .base (.push _ _) => 0
  | .base (.pop _ e z w) => e + z + w
  | .base (.jmp l) => l
  | .rdx _ _ e z w => e + z + w

def sumT : List IIns -> Nat
  | [] => 0
  | i :: p => tgS i + sumT p

def wOf (p : List IIns) (c0 : Cfg) : Nat := p.length + sumT p + c0.pc

theorem inth_lt : forall (p : List IIns) (pc : Nat) (i : IIns), inthI p pc = some i -> pc < p.length
  | [], _, i, h => by
    have h0 : (none : Option IIns) = some i := h
    cases h0
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: p, pc + 1, i, h => Nat.succ_lt_succ (inth_lt p pc i h)

theorem tg_le : forall (p : List IIns) (pc : Nat) (i : IIns), inthI p pc = some i -> tgS i <= sumT p
  | [], _, i, h => by
    have h0 : (none : Option IIns) = some i := h
    cases h0
  | j :: p, 0, i, h => by
    have e : j = i := Option.some.inj h
    rw [← e]
    exact Nat.le_add_right _ _
  | j :: p, pc + 1, i, h => Nat.le_trans (tg_le p pc i h) (Nat.le_add_left _ _)

theorem le3a (e z w : Nat) : e <= e + z + w := Nat.le_trans (Nat.le_add_right e z) (Nat.le_add_right _ w)
theorem le3b (e z w : Nat) : z <= e + z + w := Nat.le_trans (Nat.le_add_left z e) (Nat.le_add_right _ w)
theorem le3c (e z w : Nat) : w <= e + z + w := Nat.le_add_left w _

theorem next_le (p : List IIns) (W pc : Nat) (o : Option Bool) (hW : p.length + sumT p <= W) (hpc : pc <= W) :
    nextPc pc o (inthI p pc) <= W := by
  cases h : inthI p pc with
  | none => exact hpc
  | some i =>
    have hl := inth_lt p pc i h
    have ht : tgS i <= W := Nat.le_trans (tg_le p pc i h) (Nat.le_trans (Nat.le_add_left _ _) hW)
    cases i with
    | base ins =>
      cases ins with
      | push _ _ => exact Nat.le_trans (Nat.succ_le_of_lt hl) (Nat.le_trans (Nat.le_add_right _ _) hW)
      | pop _ e z w =>
        show (match o with | none => e | some false => z | some true => w) <= W
        cases o with
        | none => exact Nat.le_trans (le3a e z w) ht
        | some b => cases b with
          | false => exact Nat.le_trans (le3b e z w) ht
          | true => exact Nat.le_trans (le3c e z w) ht
      | jmp l => exact ht
    | rdx _ _ e z w =>
      show (match o with | none => e | some false => z | some true => w) <= W
      cases o with
      | none => exact Nat.le_trans (le3a e z w) ht
      | some b => cases b with
        | false => exact Nat.le_trans (le3b e z w) ht
        | true => exact Nat.le_trans (le3c e z w) ht

theorem pcbound_wOf (p : List IIns) (c0 : Cfg) : PcBound p c0 (wOf p c0) :=
  And.intro (Nat.le_add_left _ _)
    (fun pc o hpc => next_le p (wOf p c0) pc o (Nat.le_add_right _ _) hpc)

end Found.Pnp817

#print axioms Found.Pnp817.inth_lt
#print axioms Found.Pnp817.tg_le
#print axioms Found.Pnp817.le3a
#print axioms Found.Pnp817.le3b
#print axioms Found.Pnp817.le3c
#print axioms Found.Pnp817.next_le
#print axioms Found.Pnp817.pcbound_wOf

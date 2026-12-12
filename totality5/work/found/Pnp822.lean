/-
  T330 piece 822. found/Pnp822 -- bit codes of indexed programs (route (a)-2, route R1: the
  program of the simulated machine as an input string of the universal simulator).

  encI writes one instruction in front of a string (two tag bits, then its numbers in unary);
  encP writes a program as a run of 1-prefixed instructions closed by 0. decI and decP read them
  back (decI_encI, decP_encP; decP uses fuel, one unit per instruction).
    * encI, encP, bindU, dec4, dec5, decI, decP; bindU_unA, dec4_enc, dec5_enc, decI_encI, decP_encP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp774
import found.Pnp760

namespace Found.Pnp822

open Found.Pnp20 (Ins)
open Found.Pnp774 (IIns)
open Found.Pnp760 (unA decU decU_unA)

def encI : IIns -> List Bool -> List Bool
  | .base (.push r b), s => false :: false :: b :: unA r s
  | .base (.pop r e z w), s => false :: true :: unA r (unA e (unA z (unA w s)))
  | .base (.jmp l), s => true :: false :: unA l s
  | .rdx k i e z w, s => true :: true :: unA k (unA i (unA e (unA z (unA w s))))

def encP : List IIns -> List Bool -> List Bool
  | [], s => false :: s
  | i :: p, s => true :: encI i (encP p s)

def bindU {β : Type} (s : List Bool) (F : Nat -> List Bool -> Option β) : Option β :=
  match decU s with
  | none => none
  | some (i, s') => F i s'

theorem bindU_unA {β : Type} (a : Nat) (s : List Bool) (F : Nat -> List Bool -> Option β) :
    bindU (unA a s) F = F a s := by
  unfold bindU
  rw [decU_unA]

/-- Read four and five unary numbers. -/
def dec4 (s : List Bool) : Option (Prod (Prod Nat (Prod Nat (Prod Nat Nat))) (List Bool)) :=
  bindU s (fun a s1 => bindU s1 (fun b s2 => bindU s2 (fun c s3 => bindU s3 (fun d s4 =>
    some ((a, (b, (c, d))), s4)))))

def dec5 (s : List Bool) : Option (Prod (Prod Nat (Prod Nat (Prod Nat (Prod Nat Nat)))) (List Bool)) :=
  bindU s (fun a s1 => bindU s1 (fun b s2 => bindU s2 (fun c s3 => bindU s3 (fun d s4 =>
    bindU s4 (fun e s5 => some ((a, (b, (c, (d, e)))), s5))))))

theorem dec4_enc (a b c d : Nat) (s : List Bool) :
    dec4 (unA a (unA b (unA c (unA d s)))) = some ((a, (b, (c, d))), s) := by
  unfold dec4
  rw [bindU_unA, bindU_unA, bindU_unA, bindU_unA]

theorem dec5_enc (a b c d e : Nat) (s : List Bool) :
    dec5 (unA a (unA b (unA c (unA d (unA e s))))) = some ((a, (b, (c, (d, e)))), s) := by
  unfold dec5
  rw [bindU_unA, bindU_unA, bindU_unA, bindU_unA, bindU_unA]

def decI : List Bool -> Option (Prod IIns (List Bool))
  | [] => none
  | [_] => none
  | false :: false :: s => match s with
    | [] => none
    | b :: s => match decU s with
      | none => none
      | some (r, s') => some (.base (.push r b), s')
  | false :: true :: s => match dec4 s with
    | none => none
    | some ((r, (e, (z, w))), s') => some (.base (.pop r e z w), s')
  | true :: false :: s => match decU s with
    | none => none
    | some (l, s') => some (.base (.jmp l), s')
  | true :: true :: s => match dec5 s with
    | none => none
    | some ((k, (i, (e, (z, w)))), s') => some (.rdx k i e z w, s')

def decP : Nat -> List Bool -> Option (Prod (List IIns) (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: s => some ([], s)
  | n + 1, true :: s => match decI s with
    | none => none
    | some (i, s1) => match decP n s1 with
      | none => none
      | some (p, s2) => some (i :: p, s2)

theorem decI_encI (i : IIns) (s : List Bool) : decI (encI i s) = some (i, s) := by
  cases i with
  | base ins =>
    cases ins with
    | push r b =>
      show (match decU (unA r s) with | none => none | some (r, s') => some (IIns.base (Ins.push r b), s')) = _
      rw [decU_unA]
    | pop r e z w =>
      show (match dec4 (unA r (unA e (unA z (unA w s)))) with
        | none => none
        | some ((r, (e, (z, w))), s') => some (IIns.base (Ins.pop r e z w), s')) = _
      rw [dec4_enc]
    | jmp l =>
      show (match decU (unA l s) with | none => none | some (l, s') => some (IIns.base (Ins.jmp l), s')) = _
      rw [decU_unA]
  | rdx k i e z w =>
    show (match dec5 (unA k (unA i (unA e (unA z (unA w s))))) with
      | none => none
      | some ((k, (i, (e, (z, w)))), s') => some (IIns.rdx k i e z w, s')) = _
    rw [dec5_enc]

theorem decP_encP : forall (p : List IIns) (n : Nat) (s : List Bool), p.length < n -> decP n (encP p s) = some (p, s)
  | [], 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, _, _ => rfl
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | i :: p, n + 1, s, h => by
    show (match decI (encI i (encP p s)) with
      | none => none
      | some (i, s1) => match decP n s1 with
        | none => none
        | some (p, s2) => some (i :: p, s2)) = _
    rw [decI_encI]
    show (match decP n (encP p s) with | none => none | some (p', s2) => some (i :: p', s2)) = _
    rw [decP_encP p n s (Nat.lt_of_succ_lt_succ h)]

end Found.Pnp822

#print axioms Found.Pnp822.bindU_unA
#print axioms Found.Pnp822.dec4_enc
#print axioms Found.Pnp822.dec5_enc
#print axioms Found.Pnp822.decI_encI
#print axioms Found.Pnp822.decP_encP

/-
  T330 piece 238. found/Pnp238 -- programs of the register machine as bit strings (route W,
  toward W3: a universal interpreter for the register machine, needed for the time hierarchy
  by diagonalization over concrete programs).

  Numbers are unary (1^r 0). An instruction is a two-bit tag and its numbers:
      push r b : 0 0 1^r 0 b        pop r e z o : 0 1 1^r 0 1^e 0 1^z 0 1^o 0
      jmp l    : 1 0 1^l 0
  and a program is its instruction codes followed by 1 1.
    * readUn: reads a unary number; read_un: readUn (1^r 0 ++ l) = (r, l);
    * encI, decI, dec_encI: one instruction is decoded back exactly;
    * encP, decP, dec_encP: a program is decoded back exactly (fuel = code length);
    * decode_enc: decP |encP P| (encP P) = some P.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp20
import found.Pnp23

namespace Found.Pnp238

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)

def readUn : List Bool -> Nat × List Bool
  | [] => (0, [])
  | false :: l => (0, l)
  | true :: l => ((readUn l).1 + 1, (readUn l).2)

def unC (r : Nat) : List Bool := tr r ++ [false]

theorem read_un : forall (r : Nat) (l : List Bool), readUn (unC r ++ l) = (r, l)
  | 0, _ => rfl
  | r + 1, l => by
    show ((readUn (unC r ++ l)).1 + 1, (readUn (unC r ++ l)).2) = (r + 1, l)
    rw [read_un r l]

def encI : Ins -> List Bool
  | .push r b => false :: false :: (unC r ++ [b])
  | .pop r e z o => false :: true :: (unC r ++ (unC e ++ (unC z ++ unC o)))
  | .jmp l => true :: false :: unC l

def decBit : List Bool -> Option (Bool × List Bool)
  | [] => none
  | b :: l => some (b, l)

def mkPush (r : Nat) : Option (Bool × List Bool) -> Option (Ins × List Bool)
  | none => none
  | some (b, l) => some (.push r b, l)

def decPop (l : List Bool) : Ins × List Bool :=
  (.pop (readUn l).1 (readUn (readUn l).2).1 (readUn (readUn (readUn l).2).2).1
     (readUn (readUn (readUn (readUn l).2).2).2).1,
   (readUn (readUn (readUn (readUn l).2).2).2).2)

def decI : List Bool -> Option (Ins × List Bool)
  | [] => none
  | [_] => none
  | false :: false :: l => mkPush (readUn l).1 (decBit (readUn l).2)
  | false :: true :: l => some (decPop l)
  | true :: false :: l => some (.jmp (readUn l).1, (readUn l).2)
  | true :: true :: _ => none

theorem app_assoc' : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (x :: ·) (app_assoc' a b c)

theorem dec_encI (i : Ins) (rest : List Bool) : decI (encI i ++ rest) = some (i, rest) := by
  cases i with
  | push r b =>
    show mkPush (readUn ((unC r ++ [b]) ++ rest)).1 (decBit (readUn ((unC r ++ [b]) ++ rest)).2) = _
    rw [app_assoc', read_un]
    rfl
  | pop r e z o =>
    show some (decPop ((unC r ++ (unC e ++ (unC z ++ unC o))) ++ rest)) = _
    rw [app_assoc', app_assoc', app_assoc']
    show some (Ins.pop _ _ _ _, _) = _
    rw [read_un r, read_un e, read_un z, read_un o]
  | jmp l =>
    show some (Ins.jmp (readUn (unC l ++ rest)).1, (readUn (unC l ++ rest)).2) = _
    rw [read_un]

def encP : List Ins -> List Bool
  | [] => [true, true]
  | i :: P => encI i ++ encP P

def consO (i : Ins) : Option (List Ins) -> Option (List Ins)
  | none => none
  | some P => some (i :: P)

def stepO : Option (Ins × List Bool) -> (List Bool -> Option (List Ins)) -> Option (List Ins)
  | none, _ => none
  | some (i, r), k => consO i (k r)

def decP : Nat -> List Bool -> Option (List Ins)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [_] => none
  | _ + 1, true :: true :: _ => some []
  | n + 1, false :: b :: l => stepO (decI (false :: b :: l)) (fun r => decP n r)
  | n + 1, true :: false :: l => stepO (decI (true :: false :: l)) (fun r => decP n r)

theorem encI_cons (i : Ins) (rest : List Bool) : Exists fun b => Exists fun c => Exists fun l =>
    encI i ++ rest = b :: c :: l /\ (b = false \/ c = false) := by
  cases i with
  | push r b => exact Exists.intro false (Exists.intro false (Exists.intro _ (And.intro rfl (Or.inl rfl))))
  | pop r e z o => exact Exists.intro false (Exists.intro true (Exists.intro _ (And.intro rfl (Or.inl rfl))))
  | jmp l => exact Exists.intro true (Exists.intro false (Exists.intro _ (And.intro rfl (Or.inr rfl))))

theorem decP_step (n : Nat) (i : Ins) (rest : List Bool) :
    decP (n + 1) (encI i ++ rest) = consO i (decP n rest) := by
  have hd := dec_encI i rest
  cases i with
  | push r b => show stepO (decI (encI (Ins.push r b) ++ rest)) (fun r => decP n r) = _; rw [hd]; rfl
  | pop r e z o => show stepO (decI (encI (Ins.pop r e z o) ++ rest)) (fun r => decP n r) = _; rw [hd]; rfl
  | jmp l => show stepO (decI (encI (Ins.jmp l) ++ rest)) (fun r => decP n r) = _; rw [hd]; rfl

theorem dec_encP : forall (P : List Ins) (n : Nat), P.length + 1 <= n -> decP n (encP P) = some P
  | [], n, h => by
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero 0)
    | succ n => rfl
  | i :: P, n, h => by
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ n =>
      show decP (n + 1) (encI i ++ encP P) = some (i :: P)
      rw [decP_step]
      rw [dec_encP P n (Nat.le_of_succ_le_succ h)]
      rfl

theorem encI_len (i : Ins) : 1 <= (encI i).length := by
  cases i with
  | push r b => exact Nat.succ_le_succ (Nat.zero_le _)
  | pop r e z o => exact Nat.succ_le_succ (Nat.zero_le _)
  | jmp l => exact Nat.succ_le_succ (Nat.zero_le _)

theorem len_app' : forall (a b : List Bool), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem encP_len : forall P : List Ins, P.length + 1 <= (encP P).length
  | [] => Nat.succ_le_succ (Nat.zero_le 1)
  | i :: P => by
    show P.length + 1 + 1 <= (encI i ++ encP P).length
    rw [len_app']
    rw [Nat.add_comm (encI i).length]
    exact Nat.add_le_add (encP_len P) (encI_len i)

theorem decode_enc (P : List Ins) : decP (encP P).length (encP P) = some P :=
  dec_encP P _ (encP_len P)

end Found.Pnp238

#print axioms Found.Pnp238.read_un
#print axioms Found.Pnp238.dec_encI
#print axioms Found.Pnp238.dec_encP
#print axioms Found.Pnp238.encP_len
#print axioms Found.Pnp238.decode_enc
#print axioms Found.Pnp238.app_assoc'
#print axioms Found.Pnp238.encI_cons
#print axioms Found.Pnp238.decP_step
#print axioms Found.Pnp238.encI_len
#print axioms Found.Pnp238.len_app'

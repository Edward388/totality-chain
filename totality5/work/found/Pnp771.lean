/-
  T330 piece 771. found/Pnp771 -- writing block values and skeleton entries as bits (route (a)-2,
  step (viii): the guesses of the PPST simulation are bit strings of a counted length).

  Generic list codes with an accumulator (encL: a continue bit per element, then the element; a
  stop bit at the end) decode back with fuel above the length (decL_encL) and have length
  |r| + 1 + sum (w x + 1) when each element code adds w x bits (len_encL). Instances: numbers in
  unary (Pnp760.unA), cells Option Bool in two bits, a block value (pc, cell lists) of Pnp743.Val,
  skeleton entries (pairs of numbers), and the checked node V2 = (value, next skeleton entry)
  (encV2, decV2_encV2, len_encV2).
    * encL, decL, decL_encL_mem, sumW, encO, decO, encP, decP, encVal, decVal, encSk, decSk, encV2, decV2;
      decL_encL, len_encL, decO_encO, decP_encP, decVal_encVal, decV2_encV2, len_encO, len_encP,
      len_encV2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp770
import found.Pnp766

namespace Found.Pnp771

open Found.Pnp760 (unA decU decU_unA)
open Found.Pnp766 (len_unA_le)
open Found.Pnp743 (Val)
open Found.Pnp752 (V2)

section
variable {α : Type}

def encL (e : α -> List Bool -> List Bool) : List α -> List Bool -> List Bool
  | [], r => false :: r
  | x :: l, r => true :: e x (encL e l r)

def decL (d : List Bool -> Option (Prod α (List Bool))) : Nat -> List Bool -> Option (Prod (List α) (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some ([], r)
  | n + 1, true :: r => match d r with
    | none => none
    | some (x, r') => match decL d n r' with
      | none => none
      | some (l, r'') => some (x :: l, r'')

theorem decL_encL (e : α -> List Bool -> List Bool) (d : List Bool -> Option (Prod α (List Bool)))
    (hd : forall x r, d (e x r) = some (x, r)) : forall (l : List α) (n : Nat) (r : List Bool), l.length < n ->
      decL d n (encL e l r) = some (l, r)
  | [], n + 1, _, _ => rfl
  | x :: l, n + 1, r, h => by
    show (match d (e x (encL e l r)) with
      | none => none
      | some (x, r') => match decL d n r' with
        | none => none
        | some (l, r'') => some (x :: l, r'')) = _
    rw [hd x (encL e l r)]
    show (match decL d n (encL e l r) with | none => none | some (l', r'') => some (x :: l', r'')) = _
    rw [decL_encL e d hd l n r (Nat.lt_of_succ_lt_succ h)]
  | [], 0, _, h => absurd h (Nat.not_lt_zero 0)
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)

theorem decL_encL_mem (e : α -> List Bool -> List Bool) (d : List Bool -> Option (Prod α (List Bool))) :
    forall (l : List α) (n : Nat) (r : List Bool), l.length < n ->
      (forall x, x ∈ l -> forall r, d (e x r) = some (x, r)) -> decL d n (encL e l r) = some (l, r)
  | [], n + 1, _, _, _ => rfl
  | x :: l, n + 1, r, h, hd => by
    show (match d (e x (encL e l r)) with
      | none => none
      | some (x, r') => match decL d n r' with
        | none => none
        | some (l, r'') => some (x :: l, r'')) = _
    rw [hd x (List.Mem.head l) (encL e l r)]
    show (match decL d n (encL e l r) with | none => none | some (l', r'') => some (x :: l', r'')) = _
    rw [decL_encL_mem e d l n r (Nat.lt_of_succ_lt_succ h) (fun y hy => hd y (List.Mem.tail x hy))]
  | [], 0, _, h, _ => absurd h (Nat.not_lt_zero 0)
  | _ :: _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)

def sumW (w : α -> Nat) : List α -> Nat
  | [] => 0
  | x :: l => w x + 1 + sumW w l

theorem len_encL (e : α -> List Bool -> List Bool) (w : α -> Nat) (hw : forall x r, (e x r).length = r.length + w x) :
    forall (l : List α) (r : List Bool), (encL e l r).length = r.length + 1 + sumW w l
  | [], _ => rfl
  | x :: l, r => by
    show (e x (encL e l r)).length + 1 = r.length + 1 + (w x + 1 + sumW w l)
    rw [hw, len_encL e w hw l r, Nat.add_comm (w x + 1) (sumW w l), Nat.add_assoc (r.length + 1) (sumW w l) (w x)]
    rfl

end

def encO : Option Bool -> List Bool -> List Bool
  | none, r => false :: false :: r
  | some b, r => true :: b :: r

def decO : List Bool -> Option (Prod (Option Bool) (List Bool))
  | [] => none
  | [_] => none
  | false :: _ :: r => some (none, r)
  | true :: b :: r => some (some b, r)

theorem decO_encO : forall (o : Option Bool) (r : List Bool), decO (encO o r) = some (o, r)
  | none, _ => rfl
  | some _, _ => rfl

theorem len_encO : forall (o : Option Bool) (r : List Bool), (encO o r).length = r.length + 2
  | none, _ => rfl
  | some _, _ => rfl

def encP : Prod Nat Nat -> List Bool -> List Bool
  | (a, b), r => unA a (unA b r)

def decP (l : List Bool) : Option (Prod (Prod Nat Nat) (List Bool)) :=
  match decU l with
  | none => none
  | some (a, r) => match decU r with
    | none => none
    | some (b, r') => some ((a, b), r')

theorem decP_encP (x : Prod Nat Nat) (r : List Bool) : decP (encP x r) = some (x, r) := by
  cases x with
  | mk a b =>
    show (match decU (unA a (unA b r)) with
      | none => none
      | some (a, r) => match decU r with
        | none => none
        | some (b, r') => some ((a, b), r')) = _
    rw [decU_unA]
    show (match decU (unA b r) with | none => none | some (b', r') => some ((a, b'), r')) = _
    rw [decU_unA]

theorem len_encP (x : Prod Nat Nat) (r : List Bool) : (encP x r).length = r.length + (x.1 + x.2 + 2) := by
  cases x with
  | mk a b =>
    show (unA a (unA b r)).length = r.length + (a + b + 2)
    rw [len_unA_le, len_unA_le]
    show r.length + b + 1 + a + 1 = r.length + (a + b + 1 + 1)
    rw [Nat.add_right_comm (r.length + b) 1 a, Nat.add_assoc r.length b a, Nat.add_comm b a]
    rfl

/-- A block value: the pc in unary, then the cell lists. -/
def encVal (v : Val) (r : List Bool) : List Bool := unA v.1 (encL (encL encO) v.2 r)

def decVal (n : Nat) (l : List Bool) : Option (Prod Val (List Bool)) :=
  match decU l with
  | none => none
  | some (pc, r) => match decL (decL decO n) n r with
    | none => none
    | some (cs, r') => some ((pc, cs), r')

/-- The checked node: the value and the next skeleton entry. -/
def encV2 (v : V2) (r : List Bool) : List Bool := encVal v.1 (encL encP v.2 r)

def decV2 (n : Nat) (l : List Bool) : Option (Prod V2 (List Bool)) :=
  match decVal n l with
  | none => none
  | some (v, r) => match decL decP n r with
    | none => none
    | some (s, r') => some ((v, s), r')

/-- Decoding with fuel above every list length. -/
theorem decVal_encVal (v : Val) (n : Nat) (r : List Bool) (h1 : v.2.length < n)
    (h2 : forall c, c ∈ v.2 -> c.length < n) : decVal n (encVal v r) = some (v, r) := by
  cases v with
  | mk pc cs =>
    show (match decU (unA pc (encL (encL encO) cs r)) with
      | none => none
      | some (pc, r) => match decL (decL decO n) n r with
        | none => none
        | some (cs, r') => some ((pc, cs), r')) = _
    rw [decU_unA]
    show (match decL (decL decO n) n (encL (encL encO) cs r) with
      | none => none
      | some (cs', r') => some ((pc, cs'), r')) = _
    rw [decL_encL_mem (encL encO) (decL decO n) cs n r h1
      (fun c hc r' => decL_encL encO decO decO_encO c n r' (h2 c hc))]

theorem decV2_encV2 (v : V2) (n : Nat) (r : List Bool) (h1 : v.1.2.length < n)
    (h2 : forall c, c ∈ v.1.2 -> c.length < n) (h3 : v.2.length < n) : decV2 n (encV2 v r) = some (v, r) := by
  cases v with
  | mk val sk =>
    show (match decVal n (encVal val (encL encP sk r)) with
      | none => none
      | some (v, r) => match decL decP n r with
        | none => none
        | some (s, r') => some ((v, s), r')) = _
    rw [decVal_encVal val n _ h1 h2]
    show (match decL decP n (encL encP sk r) with | none => none | some (s, r') => some ((val, s), r')) = _
    rw [decL_encL encP decP decP_encP sk n r h3]

/-- The length of a node code. -/
theorem len_encV2 (v : V2) (r : List Bool) : (encV2 v r).length =
    r.length + 1 + sumW (fun x => x.1 + x.2 + 2) v.2 + 1 + sumW (fun c => 1 + sumW (fun _ => 2) c) v.1.2 + v.1.1 + 1 := by
  show (unA v.1.1 (encL (encL encO) v.1.2 (encL encP v.2 r))).length = _
  rw [len_unA_le, len_encL (encL encO) (fun c => 1 + sumW (fun _ => 2) c)
    (fun c r' => by rw [len_encL encO (fun _ => 2) len_encO c r']; exact Nat.add_assoc _ _ _) v.1.2,
    len_encL encP (fun x => x.1 + x.2 + 2) len_encP v.2 r]

end Found.Pnp771

#print axioms Found.Pnp771.decL_encL
#print axioms Found.Pnp771.decL_encL_mem
#print axioms Found.Pnp771.len_encL
#print axioms Found.Pnp771.decO_encO
#print axioms Found.Pnp771.len_encO
#print axioms Found.Pnp771.decP_encP
#print axioms Found.Pnp771.len_encP
#print axioms Found.Pnp771.decVal_encVal
#print axioms Found.Pnp771.decV2_encV2
#print axioms Found.Pnp771.len_encV2

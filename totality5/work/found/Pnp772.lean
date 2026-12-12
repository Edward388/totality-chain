/-
  T330 piece 772. found/Pnp772 -- evaluating a circuit straight from its description bits (route
  (a)-3, CVP: the evaluator a FastCheck runs, first as a function on the bits of Pnp760.encD).

  evB reads a formula code (Pnp760.encFa) and returns its value under the inputs x and the wire
  values vs together with the rest of the bits; with fuel at least the node count it returns the
  true value (evB_enc). evCB reads a circuit code (Pnp760.encCa) wire by wire, appending each value,
  and with list fuel above the number of wires returns all wire values (evCB_enc). cvp reads the
  output wire in unary and then the circuit; on the description encD C o it gives the value of
  wire o of the circuit (cvp_encD). Every case of the bit patterns is written out.
    * nodesF, mxN (total node count), evB, evCB, cvp; evB_enc, evCB_enc, mxN_ge, cvp_encD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp760

namespace Found.Pnp772

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp760 (unA encFa encCa encD decU decU_unA)

/-- The node count of a formula. -/
def nodesF : FmV (Sum Nat Nat) -> Nat
  | .var _ => 1
  | .cst _ => 1
  | .neg f => nodesF f + 1
  | .and f g => nodesF f + nodesF g + 1
  | .or f g => nodesF f + nodesF g + 1

/-- Evaluate a formula code with fuel n. -/
def evB (x : Nat -> Bool) (vs : List Bool) : Nat -> List Bool -> Option (Prod Bool (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [_] => none
  | _ + 1, [_, _] => none
  | _ + 1, false :: false :: false :: r => match decU r with
    | none => none
    | some (i, r') => some (x i, r')
  | _ + 1, false :: false :: true :: r => match decU r with
    | none => none
    | some (w, r') => some (rdW vs w, r')
  | _ + 1, false :: true :: c :: r => some (c, r)
  | n + 1, true :: false :: false :: r => match evB x vs n r with
    | none => none
    | some (b, r') => some (!b, r')
  | n + 1, true :: false :: true :: r => match evB x vs n r with
    | none => none
    | some (b, r') => match evB x vs n r' with
      | none => none
      | some (c, r'') => some (b && c, r'')
  | n + 1, true :: true :: false :: r => match evB x vs n r with
    | none => none
    | some (b, r') => match evB x vs n r' with
      | none => none
      | some (c, r'') => some (b || c, r'')
  | _ + 1, true :: true :: true :: _ => none

theorem evB_enc (x : Nat -> Bool) (vs : List Bool) :
    forall (f : FmV (Sum Nat Nat)) (n : Nat) (r : List Bool), nodesF f <= n ->
      evB x vs n (encFa f r) = some (evV (rdV x vs) f, r)
  | .var (.inl i), n + 1, r, _ => by
    show (match decU (unA i r) with | none => none | some (i, r') => some (x i, r')) = _
    rw [decU_unA]; rfl
  | .var (.inr w), n + 1, r, _ => by
    show (match decU (unA w r) with | none => none | some (w, r') => some (rdW vs w, r')) = _
    rw [decU_unA]; rfl
  | .cst true, n + 1, r, _ => rfl
  | .cst false, n + 1, r, _ => rfl
  | .neg f, n + 1, r, h => by
    show (match evB x vs n (encFa f r) with | none => none | some (b, r') => some (!b, r')) = _
    rw [evB_enc x vs f n r (Nat.le_of_succ_le_succ h)]; rfl
  | .and f g, n + 1, r, h => by
    have hf : nodesF f <= n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ h)
    have hg : nodesF g <= n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ h)
    show (match evB x vs n (encFa f (encFa g r)) with
      | none => none
      | some (b, r') => match evB x vs n r' with
        | none => none
        | some (c, r'') => some (b && c, r'')) = _
    rw [evB_enc x vs f n _ hf]
    show (match evB x vs n (encFa g r) with | none => none | some (c, r'') => some (_ && c, r'')) = _
    rw [evB_enc x vs g n r hg]; rfl
  | .or f g, n + 1, r, h => by
    have hf : nodesF f <= n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ h)
    have hg : nodesF g <= n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ h)
    show (match evB x vs n (encFa f (encFa g r)) with
      | none => none
      | some (b, r') => match evB x vs n r' with
        | none => none
        | some (c, r'') => some (b || c, r'')) = _
    rw [evB_enc x vs f n _ hf]
    show (match evB x vs n (encFa g r) with | none => none | some (c, r'') => some (_ || c, r'')) = _
    rw [evB_enc x vs g n r hg]; rfl
  | .var (.inl _), 0, _, h => absurd h (Nat.not_succ_le_zero 0)
  | .var (.inr _), 0, _, h => absurd h (Nat.not_succ_le_zero 0)
  | .cst _, 0, _, h => absurd h (Nat.not_succ_le_zero 0)
  | .neg _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | .and _ _, 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | .or _ _, 0, _, h => absurd h (Nat.not_succ_le_zero _)

/-- Evaluate a circuit code wire by wire: formula fuel F, list fuel k. -/
def evCB (x : Nat -> Bool) (F : Nat) : List Bool -> Nat -> List Bool -> Option (Prod (List Bool) (List Bool))
  | _, 0, _ => none
  | _, _ + 1, [] => none
  | vs, _ + 1, false :: r => some (vs, r)
  | vs, k + 1, true :: r => match evB x vs F r with
    | none => none
    | some (b, r') => evCB x F (vs ++ [b]) k r'

theorem evCB_enc (x : Nat -> Bool) (F : Nat) :
    forall (C : Circ) (vs : List Bool) (k : Nat) (r : List Bool), C.length < k ->
      (forall g, g ∈ C -> nodesF g <= F) -> evCB x F vs k (encCa C r) = some (accC x vs C, r)
  | [], _, k + 1, _, _, _ => rfl
  | g :: C, vs, k + 1, r, h, hF => by
    show (match evB x vs F (encFa g (encCa C r)) with
      | none => none
      | some (b, r') => evCB x F (vs ++ [b]) k r') = _
    rw [evB_enc x vs g F _ (hF g (List.Mem.head C))]
    exact evCB_enc x F C _ k r (Nat.lt_of_succ_lt_succ h) (fun g' hg' => hF g' (List.Mem.tail g hg'))
  | [], _, 0, _, h, _ => absurd h (Nat.not_lt_zero 0)
  | _ :: _, _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)

/-- The total node count of the wires (a bound on each). -/
def mxN : Circ -> Nat
  | [] => 0
  | g :: C => nodesF g + mxN C

theorem mxN_ge : forall (C : Circ) (g : FmV (Sum Nat Nat)), g ∈ C -> nodesF g <= mxN C
  | _ :: _, _, List.Mem.head _ => Nat.le_add_right _ _
  | g' :: C, g, List.Mem.tail _ h => Nat.le_trans (mxN_ge C g h) (Nat.le_add_left _ (nodesF g'))

/-- Circuit value from description bits: the output wire in unary, then the circuit. -/
def cvp (x : Nat -> Bool) (F k : Nat) (d : List Bool) : Bool :=
  match decU d with
  | none => false
  | some (o, r) => match evCB x F [] k r with
    | none => false
    | some (vs, _) => rdW vs o

theorem cvp_encD (x : Nat -> Bool) (C : Circ) (o F k : Nat) (hk : C.length < k) (hF : mxN C <= F) :
    cvp x F k (encD C o) = rdW (evalC x C) o := by
  show (match decU (unA o (encCa C [])) with
    | none => false
    | some (o, r) => match evCB x F [] k r with
      | none => false
      | some (vs, _) => rdW vs o) = _
  rw [decU_unA]
  show (match evCB x F [] k (encCa C []) with | none => false | some (vs, _) => rdW vs o) = _
  rw [evCB_enc x F C [] k [] hk (fun g hg => Nat.le_trans (mxN_ge C g hg) hF)]
  rfl

end Found.Pnp772

#print axioms Found.Pnp772.evB_enc
#print axioms Found.Pnp772.evCB_enc
#print axioms Found.Pnp772.mxN_ge
#print axioms Found.Pnp772.cvp_encD

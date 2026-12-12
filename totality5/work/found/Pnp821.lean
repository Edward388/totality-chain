/-
  T330 piece 821. found/Pnp821 -- bit descriptions of ACC0 formulas (route (a)-3: ACC0
  descriptions for the Williams frame, as Pnp760/Pnp772 do for circuits).

  encA writes a formula in front of a bit string (prefix-free: two tag bits, unary indices and
  moduli, a list as a run of 1-prefixed items closed by 0). decA and decAL read it back with fuel
  (mutual structural recursion, every pattern written out). With fuel above the nesting measure
  mz, decoding returns the formula and the rest of the string (dec_enc, decL_encL).
    * encA, encAL, decA, decAL, mz, mzL; dec_enc, decL_encL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp815
import found.Pnp760

namespace Found.Pnp821

open Found.Pnp815 (AF AFL)
open Found.Pnp760 (unA decU decU_unA)

mutual
def encA : AF -> List Bool -> List Bool
  | .var i, r => false :: false :: unA i r
  | .neg f, r => false :: true :: encA f r
  | .andG l, r => true :: false :: false :: encAL l r
  | .orG l, r => true :: false :: true :: encAL l r
  | .modG m l, r => true :: true :: unA m (encAL l r)
def encAL : AFL -> List Bool -> List Bool
  | .nil, r => false :: r
  | .cons f l, r => true :: encA f (encAL l r)
end

mutual
def decA : Nat -> List Bool -> Option (Prod AF (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, [false] => none
  | _ + 1, false :: false :: r => match decU r with
    | none => none
    | some (i, r') => some (.var i, r')
  | n + 1, false :: true :: r => match decA n r with
    | none => none
    | some (f, r') => some (.neg f, r')
  | _ + 1, [true] => none
  | _ + 1, [true, false] => none
  | n + 1, true :: false :: false :: r => match decAL n r with
    | none => none
    | some (l, r') => some (.andG l, r')
  | n + 1, true :: false :: true :: r => match decAL n r with
    | none => none
    | some (l, r') => some (.orG l, r')
  | n + 1, true :: true :: r => match decU r with
    | none => none
    | some (m, r1) => match decAL n r1 with
      | none => none
      | some (l, r') => some (.modG m l, r')
def decAL : Nat -> List Bool -> Option (Prod AFL (List Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: r => some (.nil, r)
  | n + 1, true :: r => match decA n r with
    | none => none
    | some (f, r1) => match decAL n r1 with
      | none => none
      | some (l, r2) => some (.cons f l, r2)
end

mutual
def mz : AF -> Nat
  | .var _ => 0
  | .neg f => mz f + 1
  | .andG l => mzL l + 1
  | .orG l => mzL l + 1
  | .modG _ l => mzL l + 1
def mzL : AFL -> Nat
  | .nil => 0
  | .cons f l => mz f + mzL l + 1
end

theorem lt_l (a b n : Nat) (h : a + b + 1 < n + 1) : a < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) (Nat.lt_of_succ_lt_succ h)
theorem lt_r (a b n : Nat) (h : a + b + 1 < n + 1) : b < n :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) (Nat.lt_of_succ_lt_succ h)

mutual
theorem dec_enc : forall (f : AF) (n : Nat) (r : List Bool), mz f < n -> decA n (encA f r) = some (f, r)
  | .var i, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, _ => by
      show (match decU (unA i r) with | none => none | some (i, r') => some (AF.var i, r')) = _
      rw [decU_unA]
  | .neg f, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decA n (encA f r) with | none => none | some (f, r') => some (AF.neg f, r')) = _
      rw [dec_enc f n r (Nat.lt_of_succ_lt_succ h)]
  | .andG l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decAL n (encAL l r) with | none => none | some (l, r') => some (AF.andG l, r')) = _
      rw [decL_encL l n r (Nat.lt_of_succ_lt_succ h)]
  | .orG l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decAL n (encAL l r) with | none => none | some (l, r') => some (AF.orG l, r')) = _
      rw [decL_encL l n r (Nat.lt_of_succ_lt_succ h)]
  | .modG m l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decU (unA m (encAL l r)) with
        | none => none
        | some (m, r1) => match decAL n r1 with
          | none => none
          | some (l, r') => some (AF.modG m l, r')) = _
      rw [decU_unA]
      show (match decAL n (encAL l r) with | none => none | some (l', r') => some (AF.modG m l', r')) = _
      rw [decL_encL l n r (Nat.lt_of_succ_lt_succ h)]
theorem decL_encL : forall (l : AFL) (n : Nat) (r : List Bool), mzL l < n -> decAL n (encAL l r) = some (l, r)
  | .nil, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, _ => rfl
  | .cons f l, n, r, h => match n, h with
    | 0, h => absurd h (Nat.not_lt_zero _)
    | n + 1, h => by
      show (match decA n (encA f (encAL l r)) with
        | none => none
        | some (f, r1) => match decAL n r1 with
          | none => none
          | some (l, r2) => some (AFL.cons f l, r2)) = _
      rw [dec_enc f n _ (lt_l _ _ n h)]
      show (match decAL n (encAL l r) with | none => none | some (l', r2) => some (AFL.cons f l', r2)) = _
      rw [decL_encL l n r (lt_r _ _ n h)]
end

end Found.Pnp821

#print axioms Found.Pnp821.lt_l
#print axioms Found.Pnp821.lt_r
#print axioms Found.Pnp821.dec_enc
#print axioms Found.Pnp821.decL_encL

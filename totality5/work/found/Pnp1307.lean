/-
  T330 piece 1307. found/Pnp1307 -- normalized index registers make reads short-read safe (route
  (a)-2, step (viii), PNP_MAP note 91 progress 43: the short-read machine of Pnp1237 agrees with the
  indexed machine at a read when the index register has at most m bits or the read is past the end of
  its string anyway (NShort). The normal form nrm l of a register drops the zeros at its bottom (the
  high zeros of the number, least significant bit on top); it has the same value (binV_nrm), and a
  normal form with at least n + 1 bits has value at least 2^n (nrm_big). So if every string has at
  most 2^m bits, a read through a normal form is safe (read_nrm), and while every read on the way is
  safe the short-read machine runs as the indexed machine (irun_eqN)).

  nrm, NShort; binV_nrm, nrm_big, bitAt_ge, strAt_ge, read_nrm, istep_eqN, irun_eqN.
    * nrm, NShort; binV_nrm, nrm_big, read_nrm, irun_eqN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1237
import found.Pnp1179

namespace Found.Pnp1307

open Found.Pnp20 (Ins Cfg)
open Found.Pnp774 (binV bitAt strAt IIns inthI iexec istep irun)
open Found.Pnp1179 (pw)
open Found.Pnp1234 (dp)
open Found.Pnp1237 (outW iexecW istepW irunW out_eq dp_long)

/-- The normal form of a register: the zeros at its bottom dropped. -/
def nrm : List Bool -> List Bool
  | [] => []
  | b :: l => match b, nrm l with
    | true, n => true :: n
    | false, [] => []
    | false, x :: n => false :: x :: n

/-- Every read at the program counter is safe for the short-read machine. -/
def NShort (p : List IIns) (xs : List (List Bool)) (m : Nat) (c : Cfg) : Prop :=
  forall k i e z o, inthI p c.pc = some (.rdx k i e z o) ->
    (c.regs i).length <= m \/ strAt xs k (binV (c.regs i)) = none

theorem binV_nrm : forall l : List Bool, binV (nrm l) = binV l
  | [] => rfl
  | true :: l => by
    show binV (true :: nrm l) = 2 * binV l + 1
    show 2 * binV (nrm l) + 1 = _
    rw [binV_nrm l]
  | false :: l => by
    have ih := binV_nrm l
    show binV (match false, nrm l with
      | true, n => true :: n
      | false, [] => []
      | false, x :: n => false :: x :: n) = 2 * binV l
    cases e : nrm l with
    | nil => rw [e] at ih; rw [<- ih]; rfl
    | cons x n => rw [e] at ih; show 2 * binV (x :: n) = 2 * binV l; rw [ih]

theorem nrm_big : forall (l : List Bool) (n : Nat), n + 1 <= (nrm l).length -> pw 2 n <= binV l
  | [], _, h => nomatch h
  | true :: l, n, h => by
    show pw 2 n <= 2 * binV l + 1
    cases n with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ n =>
      have h1 : n + 1 <= (nrm l).length := Nat.le_of_succ_le_succ h
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (nrm_big l n h1)) (Nat.le_succ _)
  | false :: l, n, h => by
    show pw 2 n <= 2 * binV l
    have h' : n + 1 <= (match false, nrm l with
      | true, n => true :: n
      | false, [] => []
      | false, x :: n => false :: x :: n).length := h
    cases e : nrm l with
    | nil => rw [e] at h'; exact nomatch h'
    | cons x r =>
      rw [e] at h'
      have h0 : 0 + 1 <= (nrm l).length := by rw [e]; exact Nat.succ_le_succ (Nat.zero_le _)
      cases n with
      | zero => exact Nat.le_trans (nrm_big l 0 h0) (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))
      | succ n =>
        have h1 : n + 1 <= (nrm l).length := by rw [e]; exact Nat.le_of_succ_le_succ h'
        exact Nat.mul_le_mul_left 2 (nrm_big l n h1)

theorem bitAt_ge : forall (x : List Bool) (n : Nat), x.length <= n -> bitAt x n = none
  | [], _, _ => rfl
  | _ :: _, 0, h => nomatch h
  | _ :: x, n + 1, h => bitAt_ge x n (Nat.le_of_succ_le_succ h)

theorem strAt_ge (m : Nat) : forall (xs : List (List Bool)) (k n : Nat),
    (forall x, x ∈ xs -> x.length <= pw 2 m) -> pw 2 m <= n -> strAt xs k n = none
  | [], _, _, _, _ => rfl
  | x :: _, 0, n, hx, h => bitAt_ge x n (Nat.le_trans (hx x (List.Mem.head _)) h)
  | _ :: xs, k + 1, n, hx, h => strAt_ge m xs k n (fun x q => hx x (List.Mem.tail _ q)) h

/-- A read through a normal form is safe. -/
theorem read_nrm (m : Nat) (xs : List (List Bool)) (hx : forall x, x ∈ xs -> x.length <= pw 2 m)
    (k : Nat) (l : List Bool) : (nrm l).length <= m \/ strAt xs k (binV (nrm l)) = none := by
  cases Nat.lt_or_ge m (nrm l).length with
  | inl h => exact Or.inr (strAt_ge m xs k _ hx (by rw [binV_nrm]; exact nrm_big l m h))
  | inr h => exact Or.inl h

theorem istep_eqN (m : Nat) (xs : List (List Bool)) (p : List IIns) (c : Cfg) (hc : NShort p xs m c) :
    istep xs p c = istepW m xs p c := by
  show iexec xs c (inthI p c.pc) = iexecW m xs c (inthI p c.pc)
  cases ei : inthI p c.pc with
  | none => rfl
  | some ins =>
    cases ins with
    | base ins => rfl
    | rdx k i e z o =>
      have q : strAt xs k (binV (c.regs i)) = outW m xs c.regs k i := by
        cases hc k i e z o ei with
        | inl h => exact out_eq m xs c.regs k i h
        | inr h =>
          cases Nat.lt_or_ge m (c.regs i).length with
          | inl hl =>
            obtain ⟨a1, t1, e1⟩ := dp_long m (c.regs i) hl
            rw [h]
            show none = (match dp m (c.regs i) with
              | [] => strAt xs k (binV (c.regs i))
              | _ :: _ => none)
            rw [e1]
          | inr hl => exact out_eq m xs c.regs k i hl
      show (match strAt xs k (binV (c.regs i)) with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs) =
        (match outW m xs c.regs k i with
          | none => Cfg.mk e c.regs
          | some false => Cfg.mk z c.regs
          | some true => Cfg.mk o c.regs)
      rw [q]

/-- The short-read machine runs as the indexed machine while every read is safe. -/
theorem irun_eqN (m : Nat) (xs : List (List Bool)) (p : List IIns) : forall (k : Nat) (c : Cfg),
    (forall t, t < k -> NShort p xs m (irun xs p t c)) -> irun xs p k c = irunW m xs p k c
  | 0, _, _ => rfl
  | k + 1, c, h => by
    show irun xs p k (istep xs p c) = irunW m xs p k (istepW m xs p c)
    rw [<- istep_eqN m xs p c (h 0 (Nat.succ_pos k))]
    exact irun_eqN m xs p k (istep xs p c) (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))

end Found.Pnp1307

#print axioms Found.Pnp1307.binV_nrm
#print axioms Found.Pnp1307.nrm_big
#print axioms Found.Pnp1307.bitAt_ge
#print axioms Found.Pnp1307.strAt_ge
#print axioms Found.Pnp1307.read_nrm
#print axioms Found.Pnp1307.istep_eqN
#print axioms Found.Pnp1307.irun_eqN

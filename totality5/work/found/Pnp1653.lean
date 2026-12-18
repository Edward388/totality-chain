/-
  T330 piece 1653. found/Pnp1653 -- consecutive fields of one width (route (a)-2, PNP_MAP note 91
  progress 296, completeness step H4a): the item list of the witness is a run of fields of width W
  from its start (count, then for each item its block number, pc, records and readouts). putFs P W Fs g
  places the fields Fs (each of length W) one after another from P, each as rA l [] so that the reader
  gets l back (Pnp1652.cell_val); field t sits at P + t W (fld_agree) and g is kept outside
  [P, P + |Fs| W) (putFs_out).

  AllW, nthL, putFs; fld_agree, putFs_out, fld_read.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1652
import found.Pnp1438

namespace Found.Pnp1653

set_option autoImplicit false

open Found.Pnp1294 (rA len_rA)
open Found.Pnp1651 (rdF)
open Found.Pnp1652 (Agree putR rdF_agree agree_congr putR_out agree_putR cell_val)
open Found.Pnp1438 (e_step)

/-- Every field has length W. -/
def AllW (W : Nat) : List (List Bool) -> Prop
  | [] => True
  | l :: Fs => l.length = W /\ AllW W Fs

/-- Field t of a field list (empty past the end). -/
def nthL : List (List Bool) -> Nat -> List Bool
  | [], _ => []
  | l :: _, 0 => l
  | _ :: Fs, t + 1 => nthL Fs t

/-- The fields Fs placed one after another from P. -/
def putFs (P W : Nat) : List (List Bool) -> (Nat -> Bool) -> Nat -> Bool
  | [], g => g
  | l :: Fs, g => putR P (rA l []) (putFs (P + W) W Fs g)

theorem len_rA0 (l : List Bool) : (rA l []).length = l.length := (len_rA l []).trans (Nat.add_zero _)

theorem putFs_out (W : Nat) (g : Nat -> Bool) : forall (Fs : List (List Bool)) (P p : Nat), AllW W Fs ->
    (p < P \/ P + Fs.length * W <= p) -> putFs P W Fs g p = g p
  | [], _, _, _, _ => rfl
  | l :: Fs, P, p, hw, h => by
    show putR P (rA l []) (putFs (P + W) W Fs g) p = g p
    have e : P + W + Fs.length * W = P + (Fs.length + 1) * W := e_step P W Fs.length
    rw [putR_out _ (rA l []) P p (by
      rw [len_rA0, hw.1]
      cases h with
      | inl v => exact Or.inl v
      | inr v => exact Or.inr (Nat.le_trans (Nat.le_trans (Nat.le_add_right (P + W) _) (Nat.le_of_eq e)) v))]
    apply putFs_out W g Fs (P + W) p hw.2
    cases h with
    | inl v => exact Or.inl (Nat.lt_of_lt_of_le v (Nat.le_add_right P W))
    | inr v => exact Or.inr (Nat.le_trans (Nat.le_of_eq e) v)

theorem fld_agree (W : Nat) (g : Nat -> Bool) : forall (Fs : List (List Bool)) (P t : Nat), AllW W Fs ->
    t < Fs.length -> Agree (putFs P W Fs g) (P + t * W) (rA (nthL Fs t) [])
  | [], _, t, _, ht => absurd ht (Nat.not_lt_zero t)
  | l :: Fs, P, 0, _, _ => by
    show Agree (putR P (rA l []) (putFs (P + W) W Fs g)) (P + 0 * W) (rA l [])
    rw [Nat.zero_mul, Nat.add_zero]
    exact agree_putR _ (rA l []) P
  | l :: Fs, P, t + 1, hw, ht => by
    show Agree (putR P (rA l []) (putFs (P + W) W Fs g)) (P + (t + 1) * W) (rA (nthL Fs t) [])
    rw [<- e_step P W t]
    apply agree_congr (putFs (P + W) W Fs g) _ _ _ _ (fld_agree W g Fs (P + W) t hw.2 (Nat.lt_of_succ_lt_succ ht))
    intro p hp _
    apply putR_out _ (rA l []) P p
    rw [len_rA0, hw.1]
    exact Or.inr (Nat.le_trans (Nat.le_add_right (P + W) (t * W)) hp)

/-- Field t is read back. -/
theorem fld_read (W : Nat) (g : Nat -> Bool) (Fs : List (List Bool)) (P t : Nat) (hw : AllW W Fs)
    (ht : t < Fs.length) (hl : (nthL Fs t).length = W) :
    rdF (putFs P W Fs g) (P + t * W) W [] = nthL Fs t := by
  have h := cell_val (putFs P W Fs g) (P + t * W) (nthL Fs t) (fld_agree W g Fs P t hw ht)
  rw [hl] at h
  exact h

end Found.Pnp1653

#print axioms Found.Pnp1653.len_rA0
#print axioms Found.Pnp1653.putFs_out
#print axioms Found.Pnp1653.fld_agree
#print axioms Found.Pnp1653.fld_read

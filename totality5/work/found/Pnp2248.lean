/-
  T330 piece 2248. found/Pnp2248 -- unit clauses of a tableau (boundary, acceptance, pins) as a
  Boolean-indexed family (gap reduction, window 5 side).

  A nonempty list U of unit clauses (sign, variable) is indexed by y of LU bits: the index valB y, replaced by
  0 when out of range (uI), names the unit clause nthU U (uI y). The family has one literal (c = 1) with that
  sign, reading the table at the reversed address of its variable. Every indexed clause is satisfied by the
  table exactly when every unit clause of U holds for the assignment S tb (unit_yes, unit_no; |U| at most
  2^LU, variables within the field ranges are not needed here since S reads any address).
    * UnitsOK, nthU, nthU_ok, ok_of_nthU, uI, uI_lt, uI_id, usgn, upos, unit_yes, unit_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2247

namespace Found.Pnp2248

set_option autoImplicit false

open Found.Owf99 (valB)
open Found.Pnp8 (pol)
open Found.Pnp9 (V)
open Found.Pnp231 (bitsOf len_bitsOf)
open Found.Pnp237 (Mem)
open Found.Pnp2217 (nthB)
open Found.Pnp2241 (satI)
open Found.Pnp2242 (addr valB_bits)
open Found.Pnp2243 (S satI_of satI_ex)

/-- Every unit clause of U holds for the assignment s. -/
def UnitsOK (s : V -> Bool) : List (Bool × V) -> Prop
  | [] => True
  | u :: us => pol u.1 (s u.2) = true /\ UnitsOK s us

def nthU : List (Bool × V) -> Nat -> Bool × V
  | [], _ => (true, (0, (0, 0)))
  | u :: _, 0 => u
  | _ :: us, i + 1 => nthU us i

theorem nthU_ok (s : V -> Bool) : forall (us : List (Bool × V)) (i : Nat), UnitsOK s us -> i < us.length ->
    pol (nthU us i).1 (s (nthU us i).2) = true
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => h.1
  | _ :: us, i + 1, h, hi => nthU_ok s us i h.2 (Nat.lt_of_succ_lt_succ hi)

theorem ok_of_nthU (s : V -> Bool) : forall us : List (Bool × V),
    (forall i, i < us.length -> pol (nthU us i).1 (s (nthU us i).2) = true) -> UnitsOK s us
  | [], _ => True.intro
  | _ :: us, h => And.intro (h 0 (Nat.zero_lt_succ _))
      (ok_of_nthU s us (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)))

/-- The unit index of y. -/
def uI (U : List (Bool × V)) (y : List Bool) : Nat := cond (Nat.ble (valB y + 1) U.length) (valB y) 0

theorem uI_lt (U : List (Bool × V)) (hU : 0 < U.length) (y : List Bool) : uI U y < U.length := by
  unfold uI
  cases h : Nat.ble (valB y + 1) U.length with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact hU

theorem uI_id (U : List (Bool × V)) (y : List Bool) (h : valB y < U.length) : uI U y = valB y := by
  unfold uI
  rw [Nat.ble_eq_true_of_le h]
  rfl

variable (LT LW LK : Nat) (U : List (Bool × V))

def usgn (_ : Nat) (y : List Bool) : Bool := (nthU U (uI U y)).1

def upos (_ j : Nat) (y : List Bool) : Bool := nthB (addr LT LW LK (nthU U (uI U y)).2) j

theorem unit_yes (hU : 0 < U.length) (tb : List Bool -> Bool) (h : UnitsOK (S LT LW LK tb) U) (y : List Bool) :
    satI (LT + (LW + LK)) (usgn U) (upos LT LW LK U) tb y 1 = true :=
  satI_of _ _ _ tb y 0 (nthU_ok (S LT LW LK tb) U (uI U y) h (uI_lt U hU y)) 1 (Nat.zero_lt_succ 0)

theorem unit_no (LU : Nat) (hL : U.length <= 2 ^ LU) (tb : List Bool -> Bool)
    (h : forall y : List Bool, y.length = LU -> satI (LT + (LW + LK)) (usgn U) (upos LT LW LK U) tb y 1 = true) :
    UnitsOK (S LT LW LK tb) U := by
  apply ok_of_nthU
  intro i hi
  have hv : valB (bitsOf LU i) = i := valB_bits LU i (Nat.lt_of_lt_of_le hi hL)
  have ⟨_, _, hl⟩ := satI_ex _ _ _ tb _ 1 (h (bitsOf LU i) (len_bitsOf LU i))
  have hl' : pol (nthU U (uI U (bitsOf LU i))).1 (S LT LW LK tb (nthU U (uI U (bitsOf LU i))).2) = true := hl
  rw [uI_id U _ (by rw [hv]; exact hi), hv] at hl'
  exact hl'

end Found.Pnp2248

#print axioms Found.Pnp2248.UnitsOK
#print axioms Found.Pnp2248.nthU
#print axioms Found.Pnp2248.nthU_ok
#print axioms Found.Pnp2248.ok_of_nthU
#print axioms Found.Pnp2248.uI
#print axioms Found.Pnp2248.uI_lt
#print axioms Found.Pnp2248.uI_id
#print axioms Found.Pnp2248.usgn
#print axioms Found.Pnp2248.upos
#print axioms Found.Pnp2248.unit_yes
#print axioms Found.Pnp2248.unit_no

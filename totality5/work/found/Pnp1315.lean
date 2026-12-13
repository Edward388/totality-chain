/-
  T330 piece 1315. found/Pnp1315 -- the binary comparison is the order of the values (route (a)-2,
  step (viii), PNP_MAP note 91 progress 44, part (c3): cmpL of Pnp1314 run from state s returns 0 when
  binV a < binV b, 2 when binV b < binV a and s when they are equal (cmpL_val, with cmpN the numeric
  comparison). Each bit pair moves the state by nxt, and key shows one step: the comparison of A, B
  from state nxt c d s is the comparison of 2 A + c, 2 B + d from state s. So the gadget started in
  the equal state ends at the less exit exactly when binV a < binV b (cmpB_lt, cmpB_ge)).

  cmpN, bv, nxt; ble_ff, blt_t, tri, lt2, cmpN_lt, cmpN_gt, cmpN_eq, bv_le, key, cmpE_val, cmpL_val,
  cmpB_lt, cmpB_ge.
    * cmpN; cmpL_val, cmpB_lt, cmpB_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1314

namespace Found.Pnp1315

open Found.Pnp774 (binV)
open Found.Pnp1314 (cmpE cmpL)

/-- The numeric comparison of x and y from state s (0 less, 2 greater, s equal). -/
def cmpN (x y s : Nat) : Nat :=
  match Nat.blt x y, Nat.blt y x with
  | true, true => 0
  | true, false => 0
  | false, true => 2
  | false, false => s

def bv : Bool -> Nat
  | false => 0
  | true => 1

/-- The state after one bit pair (c of the first number, d of the second). -/
def nxt : Bool -> Bool -> Nat -> Nat
  | false, false, s => s
  | false, true, _ => 0
  | true, false, _ => 2
  | true, true, s => s

theorem ble_ff : forall a b : Nat, b < a -> Nat.ble a b = false
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => ble_ff a b (Nat.le_of_succ_le_succ h)

theorem blt_t (x y : Nat) (h : x < y) : Nat.blt x y = true := Nat.ble_eq_true_of_le h

theorem tri : forall a b : Nat, a < b \/ a = b \/ b < a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, 0 => Or.inr (Or.inr (Nat.zero_lt_succ a))
  | a + 1, b + 1 =>
    match tri a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_lt_succ h))

theorem lt2 (A B c d : Nat) (h : A < B) (hc : c <= 1) : 2 * A + c < 2 * B + d := by
  have e : 2 * A + 1 + 1 = 2 * (A + 1) := by lib_nat
  have h2 : 2 * A + 1 + 1 <= 2 * B + d := by
    rw [e]; exact Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.le_add_right _ d)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hc _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2)

theorem cmpN_lt (x y s : Nat) (h : x < y) : cmpN x y s = 0 := by
  show (match Nat.blt x y, Nat.blt y x with
    | true, true => 0 | true, false => 0 | false, true => 2 | false, false => s) = 0
  rw [blt_t x y h]
  generalize Nat.blt y x = b
  cases b <;> rfl

theorem cmpN_gt (x y s : Nat) (h : y < x) : cmpN x y s = 2 := by
  show (match Nat.blt x y, Nat.blt y x with
    | true, true => 0 | true, false => 0 | false, true => 2 | false, false => s) = 2
  rw [blt_t y x h, show Nat.blt x y = false from ble_ff (x + 1) y (Nat.lt_succ_of_lt h)]

theorem cmpN_eq (x s : Nat) : cmpN x x s = s := by
  show (match Nat.blt x x, Nat.blt x x with
    | true, true => 0 | true, false => 0 | false, true => 2 | false, false => s) = s
  rw [show Nat.blt x x = false from ble_ff (x + 1) x (Nat.lt_succ_self x)]

theorem bv_le : forall c : Bool, bv c <= 1
  | false => Nat.zero_le 1
  | true => Nat.le_refl 1

/-- One bit pair. -/
theorem key (A B s : Nat) (c d : Bool) : cmpN A B (nxt c d s) = cmpN (2 * A + bv c) (2 * B + bv d) s := by
  cases tri A B with
  | inl h => rw [cmpN_lt A B _ h, cmpN_lt _ _ s (lt2 A B (bv c) (bv d) h (bv_le c))]
  | inr h' =>
    cases h' with
    | inr h => rw [cmpN_gt A B _ h, cmpN_gt _ _ s (lt2 B A (bv d) (bv c) h (bv_le d))]
    | inl h =>
      rw [<- h, cmpN_eq]
      cases c with
      | false =>
        cases d with
        | false => exact (cmpN_eq _ s).symm
        | true => exact (cmpN_lt _ _ s (Nat.lt_succ_self (2 * A))).symm
      | true =>
        cases d with
        | false => exact (cmpN_gt _ _ s (Nat.lt_succ_self (2 * A))).symm
        | true => exact (cmpN_eq _ s).symm

theorem cmpE_val : forall (b : List Bool) (s : Nat), cmpE b s = cmpN 0 (binV b) s
  | [], s => (cmpN_eq 0 s).symm
  | false :: b, s => by
    show cmpE b (nxt false false s) = cmpN (2 * 0 + bv false) (2 * binV b + bv false) s
    rw [cmpE_val b, key]
  | true :: b, s => by
    show cmpE b (nxt false true s) = cmpN (2 * 0 + bv false) (2 * binV b + bv true) s
    rw [cmpE_val b, key]

/-- The comparison of Pnp1314 is the numeric comparison of the values. -/
theorem cmpL_val : forall (a b : List Bool) (s : Nat), cmpL a b s = cmpN (binV a) (binV b) s
  | [], b, s => cmpE_val b s
  | false :: a, [], s => by
    show cmpL a [] (nxt false false s) = cmpN (2 * binV a + bv false) (2 * binV [] + bv false) s
    rw [cmpL_val a [], key]
  | true :: a, [], s => by
    show cmpL a [] (nxt true false s) = cmpN (2 * binV a + bv true) (2 * binV [] + bv false) s
    rw [cmpL_val a [], key]
  | false :: a, false :: b, s => by
    show cmpL a b (nxt false false s) = cmpN (2 * binV a + bv false) (2 * binV b + bv false) s
    rw [cmpL_val a b, key]
  | false :: a, true :: b, s => by
    show cmpL a b (nxt false true s) = cmpN (2 * binV a + bv false) (2 * binV b + bv true) s
    rw [cmpL_val a b, key]
  | true :: a, false :: b, s => by
    show cmpL a b (nxt true false s) = cmpN (2 * binV a + bv true) (2 * binV b + bv false) s
    rw [cmpL_val a b, key]
  | true :: a, true :: b, s => by
    show cmpL a b (nxt true true s) = cmpN (2 * binV a + bv true) (2 * binV b + bv true) s
    rw [cmpL_val a b, key]

/-- From the equal state the gadget takes the less exit when binV a < binV b. -/
theorem cmpB_lt (a b : List Bool) (h : binV a < binV b) : cmpL a b 1 = 0 := by
  rw [cmpL_val]; exact cmpN_lt _ _ 1 h

/-- From the equal state the gadget does not take the less exit when binV b <= binV a. -/
theorem cmpB_ge (a b : List Bool) (h : binV b <= binV a) : Not (cmpL a b 1 = 0) := by
  rw [cmpL_val]
  cases tri (binV a) (binV b) with
  | inl h' => exact absurd (Nat.lt_of_lt_of_le h' h) (Nat.lt_irrefl _)
  | inr h' =>
    cases h' with
    | inl e => rw [e, cmpN_eq]; exact Nat.noConfusion
    | inr g => rw [cmpN_gt _ _ 1 g]; exact Nat.noConfusion

end Found.Pnp1315

#print axioms Found.Pnp1315.ble_ff
#print axioms Found.Pnp1315.blt_t
#print axioms Found.Pnp1315.tri
#print axioms Found.Pnp1315.lt2
#print axioms Found.Pnp1315.cmpN_lt
#print axioms Found.Pnp1315.cmpN_gt
#print axioms Found.Pnp1315.cmpN_eq
#print axioms Found.Pnp1315.bv_le
#print axioms Found.Pnp1315.key
#print axioms Found.Pnp1315.cmpE_val
#print axioms Found.Pnp1315.cmpL_val
#print axioms Found.Pnp1315.cmpB_lt
#print axioms Found.Pnp1315.cmpB_ge

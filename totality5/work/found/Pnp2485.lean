/-
  T330 piece 2485. found/Pnp2485 -- W37 tool (z), step 4: few restrictions leave a wide bottom gate alive.
  Walls avoided: W46 (counting, no approximation); bottom layer of W43.
  A bottom gate is seen through two pair predicates: T j (the gate reads pair j) and A j p (fixing pair j to p kills no
  literal of the gate on that pair). The weight of a restriction is 0 if some fixed pair is not allowed (the gate is
  dead: constant), and otherwise 3^(number of alive pairs it reads). If every read pair allows at most 2 of its 4
  fixings, the total weight over all 5^m restrictions is at most 5^m (sum_wt), since a read pair contributes at most
  3 + 2 and an unread one 1 + 4. Hence (bad_count)
    #{rho : the gate is not dead and reads at least q alive pairs} * 3^q <= 5^m.
    * cnt4, shT, shA, wt, nd, atN, wt_eq, sumN_mul, sum_wt, bad_count.
  CIC dependence: none.
-/
import found.Pnp2483
import lib.Semi
namespace Found.Pnp2485
set_option autoImplicit false
open Found.Pnp2483 (RR opts conses allR sumN cntB sumN_app sumN_map len_mem cnt_le)
open LibAccMcsp (Mem mapB)

def cnt4 (a : Prod Bool Bool -> Bool) : Nat :=
  cond (a (false, false)) 1 0 + (cond (a (false, true)) 1 0 + (cond (a (true, false)) 1 0 + (cond (a (true, true)) 1 0 + 0)))

def shT (T : Nat -> Bool) (j : Nat) : Bool := T (j + 1)
def shA (A : Nat -> Prod Bool Bool -> Bool) (j : Nat) : Prod Bool Bool -> Bool := A (j + 1)

/-- Weight of a restriction for the gate (T, A). -/
def wt : (Nat -> Bool) -> (Nat -> Prod Bool Bool -> Bool) -> RR -> Nat
  | _, _, [] => 1
  | T, A, none :: rs => cond (T 0) 3 1 * wt (shT T) (shA A) rs
  | T, A, some p :: rs => cond (A 0 p) 1 0 * wt (shT T) (shA A) rs

/-- The gate is not dead. -/
def nd : (Nat -> Prod Bool Bool -> Bool) -> RR -> Bool
  | _, [] => true
  | A, none :: rs => nd (shA A) rs
  | A, some p :: rs => A 0 p && nd (shA A) rs

/-- Alive pairs the gate reads. -/
def atN : (Nat -> Bool) -> RR -> Nat
  | _, [] => 0
  | T, none :: rs => cond (T 0) 1 0 + atN (shT T) rs
  | T, some _ :: rs => atN (shT T) rs

theorem wt_eq : forall (rs : RR) (T : Nat -> Bool) (A : Nat -> Prod Bool Bool -> Bool),
    wt T A rs = cond (nd A rs) (3 ^ atN T rs) 0
  | [], _, _ => rfl
  | none :: rs, T, A => by
    show cond (T 0) 3 1 * wt (shT T) (shA A) rs = cond (nd (shA A) rs) (3 ^ (cond (T 0) 1 0 + atN (shT T) rs)) 0
    rw [wt_eq rs (shT T) (shA A)]
    cases nd (shA A) rs with
    | false => show cond (T 0) 3 1 * 0 = 0; rw [Nat.mul_zero]
    | true =>
      show cond (T 0) 3 1 * 3 ^ atN (shT T) rs = 3 ^ (cond (T 0) 1 0 + atN (shT T) rs)
      cases T 0 with
      | false => show 1 * 3 ^ atN (shT T) rs = 3 ^ (0 + atN (shT T) rs); rw [Nat.one_mul, Nat.zero_add]
      | true =>
        show 3 * 3 ^ atN (shT T) rs = 3 ^ (1 + atN (shT T) rs)
        rw [Nat.add_comm 1]; exact (Nat.mul_comm _ _)
  | some p :: rs, T, A => by
    show cond (A 0 p) 1 0 * wt (shT T) (shA A) rs = cond (A 0 p && nd (shA A) rs) (3 ^ atN (shT T) rs) 0
    rw [wt_eq rs (shT T) (shA A)]
    cases A 0 p with
    | false => show 0 * _ = 0; rw [Nat.zero_mul]
    | true => show 1 * _ = _; rw [Nat.one_mul]; rfl

theorem sumN_mul {α : Type} (k : Nat) (f : α -> Nat) : forall L : List α, sumN (fun x => k * f x) L = k * sumN f L
  | [] => rfl
  | x :: L => by
    show k * f x + sumN (fun x => k * f x) L = k * (f x + sumN f L)
    rw [sumN_mul k f L]; generalize f x = a; generalize sumN f L = b; lib_nat

/-- **Total weight is at most 5^m.** -/
theorem sum_wt : forall (m : Nat) (T : Nat -> Bool) (A : Nat -> Prod Bool Bool -> Bool),
    (forall j, T j = true -> cnt4 (A j) <= 2) -> sumN (wt T A) (allR m) <= 5 ^ m
  | 0, _, _, _ => Nat.le_refl 1
  | m + 1, T, A, h => by
    have ih := sum_wt m (shT T) (shA A) (fun j hj => h (j + 1) hj)
    show sumN (wt T A) (mapB _ (allR m) ++ (mapB _ (allR m) ++ (mapB _ (allR m) ++ (mapB _ (allR m) ++
      (mapB _ (allR m) ++ []))))) <= 5 ^ m * 5
    rw [sumN_app, sumN_app, sumN_app, sumN_app, sumN_app, sumN_map, sumN_map, sumN_map, sumN_map, sumN_map]
    have e : forall o : Option (Prod Bool Bool), sumN (fun r => wt T A (o :: r)) (allR m) =
        (match o with | none => cond (T 0) 3 1 | some p => cond (A 0 p) 1 0) * sumN (wt (shT T) (shA A)) (allR m) := by
      intro o
      cases o with
      | none => exact sumN_mul (cond (T 0) 3 1) (wt (shT T) (shA A)) (allR m)
      | some p => exact sumN_mul (cond (A 0 p) 1 0) (wt (shT T) (shA A)) (allR m)
    rw [e none, e (some (false, false)), e (some (false, true)), e (some (true, false)), e (some (true, true))]
    show cond (T 0) 3 1 * _ + (cond (A 0 (false, false)) 1 0 * _ + (cond (A 0 (false, true)) 1 0 * _ +
      (cond (A 0 (true, false)) 1 0 * _ + (cond (A 0 (true, true)) 1 0 * _ + 0)))) <= 5 ^ m * 5
    generalize hS : sumN (wt (shT T) (shA A)) (allR m) = S
    rw [hS] at ih
    have key : cond (T 0) 3 1 + cnt4 (A 0) <= 5 := by
      cases e0 : T 0 with
      | true =>
        have h2 := h 0 e0
        exact Nat.add_le_add_left h2 3
      | false =>
        show 1 + cnt4 (A 0) <= 5
        unfold cnt4
        cases A 0 (false, false) <;> cases A 0 (false, true) <;> cases A 0 (true, false) <;> cases A 0 (true, true) <;>
          exact Nat.le_of_ble_eq_true rfl
    have dist : cond (T 0) 3 1 * S + (cond (A 0 (false, false)) 1 0 * S + (cond (A 0 (false, true)) 1 0 * S +
        (cond (A 0 (true, false)) 1 0 * S + (cond (A 0 (true, true)) 1 0 * S + 0)))) =
        (cond (T 0) 3 1 + cnt4 (A 0)) * S := by
      unfold cnt4
      generalize cond (T 0) 3 1 = c0
      generalize cond (A 0 (false, false)) 1 0 = c1
      generalize cond (A 0 (false, true)) 1 0 = c2
      generalize cond (A 0 (true, false)) 1 0 = c3
      generalize cond (A 0 (true, true)) 1 0 = c4
      lib_nat
    rw [dist]
    exact Nat.le_trans (Nat.mul_le_mul key ih) (Nat.le_of_eq (Nat.mul_comm 5 (5 ^ m)))

/-- **Few restrictions leave the gate alive and wide.** -/
theorem bad_count (m q : Nat) (T : Nat -> Bool) (A : Nat -> Prod Bool Bool -> Bool)
    (h : forall j, T j = true -> cnt4 (A j) <= 2) :
    cntB (fun r => nd A r && Nat.ble q (atN T r)) (allR m) * 3 ^ q <= 5 ^ m := by
  apply Nat.le_trans _ (sum_wt m T A h)
  apply cnt_le
  intro r _ hp
  rw [wt_eq]
  cases e1 : nd A r with
  | false => rw [e1] at hp; exact Bool.noConfusion hp
  | true =>
    rw [e1] at hp
    have hq : q <= atN T r := Nat.le_of_ble_eq_true hp
    show 3 ^ q <= 3 ^ atN T r
    exact Nat.pow_le_pow_right (Nat.succ_pos 2) hq

end Found.Pnp2485

#print axioms Found.Pnp2485.wt_eq
#print axioms Found.Pnp2485.sumN_mul
#print axioms Found.Pnp2485.sum_wt
#print axioms Found.Pnp2485.bad_count

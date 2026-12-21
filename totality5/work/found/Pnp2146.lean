/-
  T330 piece 2146. found/Pnp2146 -- the order test of the cone loop (route (a)-2, concrete checker H10 step
  (v), part (E6) F5 (d)). The cone test also asks that the numbers increase; incB asks of each number n that
  every later number is larger (allLt n rest). IncAt runs the inner search loop (Pnp2142) for a later number
  that is not larger, with the comparison gadget of Pnp2125 as its body, and leaves by swapped exits.
  all_lt: allLt n l is the negation of that search. inc_run: the run ends at tB (allLt n rest) Yes No, every
  register is as it was, within anyBd B M (18 B + 6) steps.

  all_lt, tB_not, IncAt, inc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2145

namespace Found.Pnp2146

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp2098 (ltB)
open Found.Pnp2107 (anyB allLt)
open Found.Pnp2114 (Pos)
open Found.Pnp2115 (decNs2)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (lt_id)
open Found.Pnp2142 (AnyAt anyBd any_run)

theorem all_lt (n : Nat) : forall l : List Nat, allLt n l = !(anyB (fun v => !(ltB n v)) l)
  | [] => rfl
  | v :: l => by
    show (ltB n v && allLt n l) = !(!(ltB n v) || anyB (fun v => !(ltB n v)) l)
    rw [all_lt n l]
    cases ltB n v with
    | false => rfl
    | true => rfl

theorem tB_not (b : Bool) (Y Nn : Nat) : tB (!b) Nn Y = tB b Y Nn := by
  cases b with
  | false => rfl
  | true => rfl

/-- The order test: from o, exits Yes (every later number is larger) and No. -/
structure IncAt (q : List IIns) (o k2 pp C H X0 G Yes No : Nat) (a1 a2 oB oC E Out e1 e2 f1 f2 : Nat) : Prop where
  an : AnyAt q o k2 pp C H a1 a2 oB oC E Out e1 e2 f1 f2 No Yes
  lt : LtCpAt q oB X0 (H + 3) (G + 1) (G + 4) (G + 2) oC Out

theorem inc_run (xs : List (List Bool)) (q : List IIns) (o k2 pp C H X0 G Yes No a1 a2 oB oC E Out e1 e2 f1 f2 : Nat)
    (he : IncAt q o k2 pp C H X0 G Yes No a1 a2 oB oC E Out e1 e2 f1 f2)
    (hp : forall j, 1 <= j -> j <= 4 -> Nat.beq pp (H + j) = false)
    (hc : forall j, 1 <= j -> j <= 4 -> Nat.beq C (H + j) = false) (hpC : Nat.beq pp C = false)
    (hXH : forall j, 1 <= j -> j <= 4 -> Nat.beq X0 (H + j) = false)
    (hXG : forall j, 1 <= j -> j <= 4 -> Nat.beq X0 (G + j) = false)
    (hGH : forall a, 1 <= a -> a <= 4 -> forall j, 1 <= j -> j <= 4 -> Nat.beq (G + a) (H + j) = false)
    (B M : Nat) (z lp : List Bool) (x : Nat -> List Bool)
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g4 : x (G + 4) = [])
    (x1 : x (H + 1) = []) (x2 : x (H + 2) = []) (x3 : x (H + 3) = []) (x4 : x (H + 4) = [])
    (hXB : (x X0).length <= B) (hpp : x pp = lp) (hP : Pos xs k2 (binV lp) z) (hB : lp.length + z.length <= B)
    (hC : x C = onesL M) :
    Exists fun N => Exists fun y => N <= anyBd B M (18 * B + 6) /\
      IRuns xs q N o x (tB (allLt (binV (x X0)) (decNs2 M z).1) Yes No) y /\ forall i, y i = x i := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  let n := binV (x X0)
  have hb : forall y : Nat -> List Bool, (forall i, Nat.beq i (H + 1) = false -> Nat.beq i (H + 2) = false ->
      Nat.beq i (H + 3) = false -> Nat.beq i (H + 4) = false -> y i = x i) -> y (H + 4) = [] -> (y (H + 3)).length <= B ->
      Exists fun N => Exists fun y' => N <= 18 * B + 6 /\
        IRuns xs q N oB y (tB (!((fun v => !(ltB n v)) (binV (y (H + 3))))) oC Out) y' /\ forall i, y' i = y i := by
    intro y fy _ yl
    have fr : forall R, (forall j, 1 <= j -> j <= 4 -> Nat.beq R (H + j) = false) -> y R = x R := fun R hR =>
      fy R (hR 1 l1 l4) (hR 2 l2 u2) (hR 3 l3 u3) (hR 4 l4 u4)
    obtain ⟨N, y', b, R, e⟩ := lt_id xs q oB X0 (H + 3) (G + 1) (G + 4) (G + 2) oC Out he.lt (hXH 3 l3 u3) (hXG 1 l1 l4)
      (hXG 4 l4 u4) (hXG 2 l2 u2) (hcd' _ _ (hGH 1 l1 l4 3 l3 u3)) (hcd' _ _ (hGH 4 l4 u4 3 l3 u3))
      (hcd' _ _ (hGH 2 l2 u2 3 l3 u3)) (hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl)))
      (hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))) (gg G 4 2 (Nat.le_of_ble_eq_true rfl)) y
      (by rw [fr (G + 1) (hGH 1 l1 l4)]; exact g1) (by rw [fr (G + 4) (hGH 4 l4 u4)]; exact g4)
      (by rw [fr (G + 2) (hGH 2 l2 u2)]; exact g2)
    rw [fr X0 hXH] at R b
    have bd : 9 * ((x X0).length + (y (H + 3)).length) + 6 <= 18 * B + 6 := by
      have e2 : 18 * B + 6 = 9 * (B + B) + 6 := by lib_nat
      rw [e2]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add hXB yl)) 6
    refine ⟨N, y', Nat.le_trans b bd, ?_, e⟩
    show IRuns xs q N oB y (tB (!(!(ltB n (binV (y (H + 3)))))) oC Out) y'
    cases c : ltB n (binV (y (H + 3))) with
    | false => rw [c] at R; exact R
    | true => rw [c] at R; exact R
  obtain ⟨N, y, b, R, e⟩ := any_run xs q o k2 pp C H a1 a2 oB oC E Out e1 e2 f1 f2 No Yes he.an hp hc hpC
    (fun v => !(ltB n v)) (18 * B + 6) B M z lp x hb hpp hP hB hC x1 x2 x3 x4
  refine ⟨N, y, b, ?_, e⟩
  rw [all_lt n, tB_not] at *
  exact R

end Found.Pnp2146

#print axioms Found.Pnp2146.all_lt
#print axioms Found.Pnp2146.tB_not
#print axioms Found.Pnp2146.inc_run

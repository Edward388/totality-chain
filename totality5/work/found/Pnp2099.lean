/-
  T330 piece 2099. found/Pnp2099 -- the touch test on a skeleton table is a comparison of high fields
  (route (a)-2, concrete checker H10 step (v), part (E2) of PNP_MAP note 91 progress 723): the touch
  predicate tp (Pnp1287) on the skeleton skH s K tb (Pnp1387) at segment size 2^s compares the window
  start of block m with the segment of block w. The window start of block v is lo_v + 2^s hi_v with
  lo_v < 2^s, so its segment is hi_v (seg_hi) and the touch test at block m is hi_m <= hi_w + e
  (tp_hi). A checker branch therefore needs only the two high fields to decide it.

  ble_false, seg_hi, tp_hi.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2098
import found.Pnp1387
import found.Pnp1287
import found.Pnp713
import found.Pnp1373
import found.Pnp2092

namespace Found.Pnp2099

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp740 (nthP skL nthP_skL)

theorem ble_false {a c : Nat} (h : c < a) : Nat.ble a c = false := by
  cases e : Nat.ble a c with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true e)) (Nat.lt_irrefl c)

theorem e_mb (b x : Nat) : x * b + b = b * (x + 1) := by
  rw [Nat.mul_comm x b]
  rfl

theorem seg_hi (b lo hi : Nat) (hb : 1 <= b) (hl : lo < b) : Found.Pnp707.segI b (lo + b * hi) = hi := by
  refine Found.Pnp713.segI_eq b hb (lo + b * hi) hi ?_ ?_
  · rw [Nat.mul_comm hi b]
    exact Nat.le_add_left _ _
  · rw [Nat.mul_comm hi b, Nat.add_comm (b * hi) b]
    exact Nat.add_lt_add_right hl _

theorem tp_hi (s K : Nat) (tb : Nat -> Nat -> Found.Pnp1387.Cell) (r e w m : Nat) (hr : r < K)
    (hlo : forall v, binV (tb v r).1 < pw 2 s) :
    Found.Pnp1287.tp (pw 2 s) (Found.Pnp1387.skH s K tb) r e w m =
      Nat.ble (binV (tb m r).2.1) (binV (tb w r).2.1 + e) := by
  have hb : 1 <= pw 2 s := Found.Pnp1373.pw_pos s
  have hv : forall v, (nthP (Found.Pnp1387.skH s K tb v) r).1 = binV (tb v r).1 + pw 2 s * binV (tb v r).2.1 := by
    intro v
    show (nthP (skL _ K) r).1 = _
    rw [nthP_skL _ K r hr]
  show (!(Nat.ble ((Found.Pnp707.segI (pw 2 s) (nthP (Found.Pnp1387.skH s K tb w) r).1 + e) * pw 2 s + pw 2 s)
    (nthP (Found.Pnp1387.skH s K tb m) r).1)) = _
  rw [hv w, hv m, seg_hi _ _ _ hb (hlo w), e_mb]
  cases c : Nat.ble (binV (tb m r).2.1) (binV (tb w r).2.1 + e) with
  | true =>
    have h1 : binV (tb m r).2.1 + 1 <= binV (tb w r).2.1 + e + 1 := Nat.succ_le_succ (Nat.le_of_ble_eq_true c)
    have h2 : binV (tb m r).1 + pw 2 s * binV (tb m r).2.1 < pw 2 s * (binV (tb w r).2.1 + e + 1) := by
      refine Nat.lt_of_lt_of_le ?_ (Found.Pnp2092.mul_le_l _ h1)
      rw [<- e_mb, Nat.mul_comm (binV (tb m r).2.1) (pw 2 s), Nat.add_comm (pw 2 s * _) (pw 2 s)]
      exact Nat.add_lt_add_right (hlo m) _
    rw [ble_false h2]
    rfl
  | false =>
    have h1 : binV (tb w r).2.1 + e + 1 <= binV (tb m r).2.1 := by
      cases Found.Pnp2092.lt_or_ge' (binV (tb w r).2.1 + e) (binV (tb m r).2.1) with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at c; cases c
    have h2 : pw 2 s * (binV (tb w r).2.1 + e + 1) <= binV (tb m r).1 + pw 2 s * binV (tb m r).2.1 :=
      Nat.le_trans (Found.Pnp2092.mul_le_l _ h1) (Nat.le_add_left _ _)
    rw [Nat.ble_eq_true_of_le h2]
    rfl

end Found.Pnp2099

#print axioms Found.Pnp2099.ble_false
#print axioms Found.Pnp2099.e_mb
#print axioms Found.Pnp2099.seg_hi
#print axioms Found.Pnp2099.tp_hi

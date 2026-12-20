/-
  T330 piece 2100. found/Pnp2100 -- the last-toucher check on the copied table from the high fields
  (route (a)-2, concrete checker H10 step (v), part (E2b) of PNP_MAP note 91 progress 723): in the table
  tbT read from y (Pnp1415) the low field of a cell has s bits, so it is below 2^s (tbT_lo) and the
  touch test is the comparison of the high fields hiR (tp_tbT, by tp_hi of Pnp2099). LCk only evaluates
  its predicate at two places (lck_congr), so the Bool test LCkB (Pnp2098) of the comparison predicate
  gives the check hallY asks for at one index (lckY_sound).

  hiR, tbT_lo, tp_tbT, lck_congr, lckY_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2099
import found.Pnp1415
import found.Pnp1425

namespace Found.Pnp2100

set_option autoImplicit false

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1286 (LCk)

/-- The high field of the cell of register r at block m in the table read from string k. -/
def hiR (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh r m : Nat) : Nat :=
  binV (Found.Pnp1289.rdL xs k (Found.Pnp1415.cPos psK m r + s) wh [])

theorem tbT_lo (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L r : Nat) :
    forall v, binV (Found.Pnp1415.tbT xs k psK s wh L v r).1 < pw 2 s := by
  intro v
  show binV (Found.Pnp1289.rdL xs k (Found.Pnp1415.cPos psK v r) s []) < pw 2 s
  have h := Found.Pnp1373.binV_lt (Found.Pnp1289.rdL xs k (Found.Pnp1415.cPos psK v r) s [])
  rw [Found.Pnp1425.len_s] at h
  exact h

theorem tp_tbT (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L K r e w m : Nat) (hr : r < K) :
    Found.Pnp1287.tp (pw 2 s) (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s wh L)) r e w m =
      Nat.ble (hiR xs k psK s wh r m) (hiR xs k psK s wh r w + e) :=
  Found.Pnp2099.tp_hi s K _ r e w m hr (tbT_lo xs k psK s wh L r)

theorem lck_congr (p q : Nat -> Bool) (hpq : forall m, p m = q m) (n : Nat) (fl : Bool) (u w' : Nat)
    (h : LCk p n fl u w') : LCk q n fl u w' := by
  cases fl with
  | false =>
    intro hw
    rw [<- hpq w']
    exact h hw
  | true =>
    obtain ⟨h1, h2, h3⟩ := (h : u < n /\ p u = true /\ (u < w' -> w' < n -> p w' = false))
    refine ⟨h1, ?_, fun a b => ?_⟩
    · rw [<- hpq u]; exact h2
    · rw [<- hpq w']; exact h3 a b

theorem lckY_sound (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s wh L K r e j : Nat) (hr : r < K)
    (fl : Bool) (u w' : Nat)
    (h : Found.Pnp2098.LCkB (fun m => Nat.ble (hiR xs k psK s wh r m) (hiR xs k psK s wh r (j + 1) + e)) (j + 1) fl u w' = true) :
    LCk (Found.Pnp1287.tp (pw 2 s) (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s wh L)) r e (j + 1)) (j + 1) fl u w' :=
  lck_congr _ _ (fun m => (tp_tbT xs k psK s wh L K r e (j + 1) m hr).symm) (j + 1) fl u w'
    (Found.Pnp2098.lckB_sound _ (j + 1) fl u w' h)

end Found.Pnp2100

#print axioms Found.Pnp2100.tbT_lo
#print axioms Found.Pnp2100.tp_tbT
#print axioms Found.Pnp2100.lck_congr
#print axioms Found.Pnp2100.lckY_sound

/-
  T330 piece 2844. found/Pnp2844 -- W53s attack (b1b), step b1b-4a: inputs with an even number of zeros as free
  inputs plus one parity input, and two-form gates.
  The parity colouring blocks a one-colour restriction (PNP_67, W53colR); the hard part is the mod 3 colour on inputs
  with an even number of zeros (W53even3). Such inputs on m + 1 positions are exactly ext2 m x: the first m inputs x
  are free and the last one is zp x m, the parity of the zeros among them (zp_ext2: ext2 m x has an even number of
  zeros; ext2_even: every input with an even number of zeros is of this form on its first m positions). AND is kept
  (and_ext2), and a gate on ext2 m x becomes a two-form gate: a function of the linear form lsum a x m and of zp x m
  (lsum_ext2, cnt_ext2). So W53even3 reduces to a lower bound for MOD_3 of two-form gates computing AND_m (W53g2).
    * zp, ext2, zp_and, ext2_lt, ext2_m, lsum_ext2lo, lsum_ext2, and_ext2, zp_low, zp_ext2, TG, tval, cnt2, toTG,
      cnt_ext2, even3_g2.
  CIC dependence: none.
-/
import found.Pnp2839
namespace Found.Pnp2844
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)

/-- zp x m: the number of zeros among x 0, ..., x (m - 1) is even. -/
def zp (x : Nat -> Bool) : Nat -> Bool
  | 0 => true
  | m + 1 => cond (x m) (zp x m) (!zp x m)

/-- The first m inputs are x, the input m is the parity bit zp x m, the rest are 1. -/
def ext2 (m : Nat) (x : Nat -> Bool) (i : Nat) : Bool :=
  cond (Nat.blt i m) (x i) (cond (Nat.beq i m) (zp x m) true)

theorem zp_and (x : Nat -> Bool) : forall m, LibAccDagAnd.andB x m = true -> zp x m = true
  | 0, _ => rfl
  | m + 1, h => by
    show cond (x m) (zp x m) (!zp x m) = true
    rw [Found.Pnp2832.and_r _ _ h, zp_and x m (Found.Pnp2832.and_l _ _ h)]
    rfl

theorem ext2_lt (m : Nat) (x : Nat -> Bool) (i : Nat) (h : i < m) : ext2 m x i = x i := by
  have hb : Nat.blt i m = true := Nat.ble_eq_true_of_le h
  show cond (Nat.blt i m) _ _ = _
  rw [hb]
  rfl

theorem ext2_m (m : Nat) (x : Nat -> Bool) : ext2 m x m = zp x m := by
  show cond (Nat.blt m m) _ (cond (Nat.beq m m) (zp x m) true) = _
  have hb : Nat.blt m m = false := by
    cases eb : Nat.blt m m with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true eb) (Nat.not_succ_le_self m)
  rw [hb, Found.Pnp2825.beq_self]
  rfl

theorem lsum_ext2lo (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) : forall n, n ≤ m -> lsum a (ext2 m x) n = lsum a x n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a (ext2 m x) n + cond (ext2 m x n) (a n) 0 = lsum a x n + cond (x n) (a n) 0
    rw [lsum_ext2lo a m x n (Nat.le_of_succ_le h), ext2_lt m x n h]

/-- **A gate on ext2 m x reads the linear form of x and the parity bit.** -/
theorem lsum_ext2 (a : Nat -> Nat) (m : Nat) (x : Nat -> Bool) :
    lsum a (ext2 m x) (m + 1) = lsum a x m + cond (zp x m) (a m) 0 := by
  show lsum a (ext2 m x) m + cond (ext2 m x m) (a m) 0 = _
  rw [lsum_ext2lo a m x m (Nat.le_refl m), ext2_m]

theorem and_lo2 (m : Nat) (x : Nat -> Bool) : forall n, n ≤ m -> LibAccDagAnd.andB (ext2 m x) n = LibAccDagAnd.andB x n
  | 0, _ => rfl
  | n + 1, h => by
    show (LibAccDagAnd.andB (ext2 m x) n && ext2 m x n) = (LibAccDagAnd.andB x n && x n)
    rw [and_lo2 m x n (Nat.le_of_succ_le h), ext2_lt m x n h]

/-- **AND is kept.** -/
theorem and_ext2 (m : Nat) (x : Nat -> Bool) : LibAccDagAnd.andB (ext2 m x) (m + 1) = LibAccDagAnd.andB x m := by
  show (LibAccDagAnd.andB (ext2 m x) m && ext2 m x m) = _
  rw [and_lo2 m x m (Nat.le_refl m), ext2_m]
  cases ha : LibAccDagAnd.andB x m with
  | false => rfl
  | true => rw [zp_and x m ha]; rfl

theorem zp_low (m : Nat) (x : Nat -> Bool) : forall n, n ≤ m -> zp (ext2 m x) n = zp x n
  | 0, _ => rfl
  | n + 1, h => by
    show cond (ext2 m x n) (zp (ext2 m x) n) (!zp (ext2 m x) n) = cond (x n) (zp x n) (!zp x n)
    rw [zp_low m x n (Nat.le_of_succ_le h), ext2_lt m x n h]

/-- **ext2 m x has an even number of zeros on m + 1 positions.** -/
theorem zp_ext2 (m : Nat) (x : Nat -> Bool) : zp (ext2 m x) (m + 1) = true := by
  show cond (ext2 m x m) (zp (ext2 m x) m) (!zp (ext2 m x) m) = true
  rw [zp_low m x m (Nat.le_refl m), ext2_m]
  cases zp x m <;> rfl

/-- A two-form gate: a coefficient function and a value table on (linear form, parity bit). -/
abbrev TG := (Nat -> Nat) × (Nat -> Bool -> Bool)

def tval (m : Nat) (h : TG) (x : Nat -> Bool) : Bool := h.2 (lsum h.1 x m) (zp x m)

def cnt2 (m : Nat) (x : Nat -> Bool) : List TG -> Nat
  | [] => 0
  | h :: hs => cond (tval m h x) 1 0 + cnt2 m x hs

/-- The two-form gate of a gate on m + 1 inputs. -/
def toTG (m : Nat) (g : Gate) : TG := (g.1, fun v b => g.2 (v + cond b (g.1 m) 0))

/-- **Counting gates on ext2 m x is counting two-form gates on x.** -/
theorem cnt_ext2 (m : Nat) (x : Nat -> Bool) : forall gs : List Gate,
    cnt (m + 1) (ext2 m x) gs = cnt2 m x (gs.map (toTG m))
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum g.1 (ext2 m x) (m + 1))) 1 0 + cnt (m + 1) (ext2 m x) gs =
      cond (g.2 (lsum g.1 x m + cond (zp x m) (g.1 m) 0)) 1 0 + cnt2 m x (gs.map (toTG m))
    rw [lsum_ext2, cnt_ext2 m x gs]

/-- **Reduction W53even3 to W53g2.** If the mod 3 colour cuts every input with a zero and an even number of zeros,
  then the two-form gates (same number) cut every input with a zero on m inputs mod 3, against the all-ones input. -/
theorem even3_g2 (m : Nat) (gs : List Gate)
    (h3 : forall y, LibAccDagAnd.andB y (m + 1) = false -> zp y (m + 1) = true -> Found.Pnp2832.cut3 (m + 1) gs y = true)
    (x : Nat -> Bool) (hx : LibAccDagAnd.andB x m = false) :
    (Nat.beq (md 3 (cnt2 m x (gs.map (toTG m)))) (md 3 (cnt2 m (fun _ => true) (gs.map (toTG m))))) = false := by
  have h := h3 (ext2 m x) (by rw [and_ext2]; exact hx) (zp_ext2 m x)
  unfold Found.Pnp2832.cut3 at h
  have e1 := cnt_ext2 m x gs
  have e2 : cnt (m + 1) (fun _ => true) gs = cnt2 m (fun _ => true) (gs.map (toTG m)) := by
    rw [← cnt_ext2 m (fun _ => true) gs]
    exact (Found.Pnp2678.cnt_congr (m + 1) (ext2 m (fun _ => true)) (fun _ => true) (fun k hk => by
      cases Nat.lt_or_ge k m with
      | inl hl => exact ext2_lt m _ k hl
      | inr hg =>
        have e : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
        rw [e, ext2_m]
        exact zp_and (fun _ => true) m (Found.Pnp2678.andB_one m)) gs).symm
  rw [e1, e2] at h
  cases eb : Nat.beq (md 3 (cnt2 m x (gs.map (toTG m)))) (md 3 (cnt2 m (fun _ => true) (gs.map (toTG m)))) with
  | false => rfl
  | true => rw [eb] at h; exact nomatch h

end Found.Pnp2844

#print axioms Found.Pnp2844.zp_and
#print axioms Found.Pnp2844.ext2_lt
#print axioms Found.Pnp2844.ext2_m
#print axioms Found.Pnp2844.lsum_ext2lo
#print axioms Found.Pnp2844.lsum_ext2
#print axioms Found.Pnp2844.and_lo2
#print axioms Found.Pnp2844.and_ext2
#print axioms Found.Pnp2844.zp_low
#print axioms Found.Pnp2844.zp_ext2
#print axioms Found.Pnp2844.cnt_ext2
#print axioms Found.Pnp2844.even3_g2

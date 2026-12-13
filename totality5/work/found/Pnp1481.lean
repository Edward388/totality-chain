/-
  T330 piece 1481. found/Pnp1481 -- the record condition at the claim width (route (a)-2, PNP_MAP
  note 91 progress 110 (1)): a claim cell has width W, so its node bits L after the flag have W - 1
  bits while the own cells of a node are read with W-bit node bits. The cell position binV (rA ps p)
  is val ps + 2^|ps| binV p, so it depends on the value of p only (own_val), and a value below 2^W has
  the same own cells under L and under bitsW W (lt_cell: the node bits of a W-bit cell are below 2^W).
  on_tvC: the "on" part of EntOk for the table values with the claim cell width (no length condition
  on L, only fl :: L of length W).

  own_val, pw_succ_le, lt_cell, on_tvC.
    * own_val, lt_cell, on_tvC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1480

namespace Found.Pnp1481

open Found.Pnp774 (binV)
open Found.Pnp690 (look)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 gLL)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (lk vw)
open Found.Pnp1287 (prP)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (appO nN)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1479 (tv tvF)

/-- Own cells depend on the value of the node bits only. -/
theorem own_val (xs : List (List Bool)) (k W : Nat) (ps a b : List Bool) (h : binV a = binV b) :
    ownO xs k W ps a = ownO xs k W ps b := by
  unfold ownO
  rw [Found.Pnp1343.binV_rA ps a, Found.Pnp1343.binV_rA ps b, h]

theorem pw_succ_le : forall n, pw 2 n <= pw 2 (n + 1)
  | n => by
    show pw 2 n <= 2 * pw 2 n
    rw [Nat.two_mul]
    exact Nat.le_add_right _ _

/-- The node bits of a W-bit cell are below 2^W. -/
theorem lt_cell (fl : Bool) (L : List Bool) (W : Nat) (h : (fl :: L).length = W) : binV L < pw 2 W := by
  rw [← h]
  exact Nat.lt_of_lt_of_le (Found.Pnp1373.binV_lt L) (pw_succ_le L.length)

/-- The "on" part of the record condition for the table values, claim cell width. -/
theorem on_tvC (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k W nk Ps pcT skT e.1)
    (kc : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r dd : Nat) (hr : r < kc) (hd : dd < 2)
    (hfl : (C (j + 1) r dd).1 = true)
    (hc : J (C (j + 1) r dd).2 = true \/ Exists fun a => lk w (C (j + 1) r dd).2 = some a)
    (fl : Bool) (L : List Bool) (hL : (fl :: L).length = W) (hu : binV L = (C (j + 1) r dd).2) :
    Exists fun pc => Exists fun f : Nat -> List (Option Bool) =>
      nthA v0 (mapFst (look (vw d J (tv xs k W nk Ps pcT skT) w) (prP kc C (j + 1)))) (r + r + dd + 1) = (pc, gLL f nk) /\
      Exists fun k' => decC (ownO xs k W (Ps r) L) = appO (f r) (nN k') := by
  have b : binV (bitsW W (binV L)) = binV L := binV_bitsW W (binV L) (lt_cell fl L W hL)
  have e : ownO xs k W (Ps r) L = ownO xs k W (Ps r) (bitsW W (binV L)) := own_val xs k W (Ps r) L _ b.symm
  obtain ⟨pc, f, h1, k', h2⟩ := Found.Pnp1479.on_tv xs k W nk Ps pcT skT d J w hw kc C j r dd hr hd hfl hc
    (bitsW W (binV L)) (Found.Pnp1385.len_bitsW W (binV L)) (b.trans hu)
  exact ⟨pc, f, h1, k', by rw [e]; exact h2⟩

end Found.Pnp1481

#print axioms Found.Pnp1481.own_val
#print axioms Found.Pnp1481.pw_succ_le
#print axioms Found.Pnp1481.lt_cell
#print axioms Found.Pnp1481.on_tvC

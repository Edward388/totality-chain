/-
  T330 piece 1413. found/Pnp1413 -- one field with its own supply register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 80): the skeleton cell low ++ hi ++ lb has three fields of different widths,
  so the field reader of Pnp1335 is given the supply register Sp as a parameter. FldSAt q o k Sp G D:
  copy Sp into the counter G + 1 (temporary G + 2), then read the counter's width of string k at the
  binary position G + 3 onto D (increment temporary G + 4). fldS_run: as fld_run (Pnp1335), with the
  supply Sp kept and G + 0 untouched).

  FldSAt; fldS_run.
    * FldSAt; fldS_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1412

namespace Found.Pnp1413

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (RdAt rdL hcd')
open Found.Pnp1294 (CopyAt copy_run)
open Found.Pnp1325 (nb)
open Found.Pnp1334 (rd_runP)
open Found.Pnp1326 (len_ones1)
open Found.Pnp1335 (e_fld)

structure FldSAt (q : List IIns) (o k Sp G D : Nat) : Prop where
  cp : CopyAt q o Sp (G + 1) (G + 2) (o + 12)
  rd : RdAt q (o + 12) k (G + 3) D (G + 1) (G + 4)

/-- One field of width w (the ones in the supply Sp) into register D. -/
theorem fldS_run (xs : List (List Bool)) (q : List IIns) (o k Sp G D : Nat) (he : FldSAt q o k Sp G D)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq Sp (G + j) = false) (hSD : Nat.beq Sp D = false)
    (w : Nat) (l acc : List Bool) (x : Nat -> List Bool)
    (h0 : x Sp = onesL w) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = l)
    (h4 : x (G + 4) = []) (hd : x D = acc) :
    Exists fun N => Exists fun y => N + 6 * ones (y (G + 3)) <= 21 * w + 3 + 6 * ones l /\
      IRuns xs q N o x (o + 25) y /\ y Sp = onesL w /\ y (G + 1) = [] /\ y (G + 2) = [] /\
      binV (y (G + 3)) = binV l + w /\ y (G + 4) = [] /\ y D = rdL xs k (binV l) w acc /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false -> y i = x i) /\
      (y (G + 3)).length <= l.length + w := by
  have DG : forall j, 1 <= j -> j <= 4 -> Nat.beq (G + j) D = false := fun j h h' => hcd' _ _ (hD j h h')
  have SG : forall j, 1 <= j -> j <= 4 -> Nat.beq (G + j) Sp = false := fun j h h' => hcd' _ _ (hS j h h')
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o Sp (G + 1) (G + 2) (o + 12) he.cp
    (hS 2 l2 u2) (nb G 1 2 rfl) (hS 1 l1 u1) (SG 1 l1 u1) (SG 2 l2 u2) (onesL w) [] x h0 h1 h2
  rw [len_ones1] at b1
  have y1c : y1 (G + 1) = onesL w := by rw [c1]; exact Found.Pnp1294.app_nil2 _
  have y1p : y1 (G + 3) = l := by rw [k1 _ (SG 3 l3 u3) (nb G 3 1 rfl) (nb G 3 2 rfl)]; exact h3
  have y1t : y1 (G + 4) = [] := by rw [k1 _ (SG 4 l4 u4) (nb G 4 1 rfl) (nb G 4 2 rfl)]; exact h4
  have y1d : y1 D = acc := by
    rw [k1 _ (hcd' _ _ hSD) (hD 1 l1 u1) (hD 2 l2 u2)]; exact hd
  obtain ⟨N2, y, b2, R2, yc, yp, yt, yd, yk, yl⟩ := rd_runP xs q (o + 12) k (G + 3) D (G + 1) (G + 4) he.rd
    (nb G 3 4 rfl) (hD 3 l3 u3) (hD 4 l4 u4) (hD 1 l1 u1)
    (nb G 3 1 rfl) (nb G 4 1 rfl) (DG 4 l4 u4) (DG 3 l3 u3) (nb G 1 3 rfl) (nb G 1 4 rfl)
    w y1 l acc y1c y1p y1t y1d
  have ySp : y Sp = onesL w := by rw [yk _ (hS 1 l1 u1) (hS 3 l3 u3) (hS 4 l4 u4) hSD]; exact a1
  refine ⟨N1 + N2, y, e_fld N1 N2 _ _ w b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ySp, yc, ?_, yp, yt, yd, ?_, yl⟩
  · rw [yk _ (nb G 2 1 rfl) (nb G 2 3 rfl) (nb G 2 4 rfl) (DG 2 l2 u2)]; exact t1
  · intro i hi hiD
    cases hb : Nat.beq i Sp with
    | true =>
      have e : i = Sp := Nat.eq_of_beq_eq_true hb
      rw [e, ySp, h0]
    | false =>
      rw [yk i (hi 1 l1 u1) (hi 3 l3 u3) (hi 4 l4 u4) hiD, k1 i hb (hi 1 l1 u1) (hi 2 l2 u2)]

end Found.Pnp1413

#print axioms Found.Pnp1413.fldS_run

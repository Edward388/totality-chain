/-
  T330 piece 1335. found/Pnp1335 -- one field of the witness into a register (route (a)-2, step
  (viii), PNP_MAP note 91 progress 46, part (c2): the checker reads the witness in order; each field
  has the fixed width w kept as w ones in a supply register. FldAt q o k G D is twenty-five
  instructions on the work registers G .. G + 4 (supply G, counter G + 1, copy temporary G + 2,
  binary position G + 3, increment temporary G + 4): copy the supply into the counter (CopyAt,
  Pnp1294), then read w bits of string k onto D (RdAt, Pnp1289). fld_run: with the potential 6 ones
  of the position, N + 6 ones (y (G + 3)) <= 21 w + 3 + 6 ones l; D gets rdL k (binV l) w acc, the
  position moves by w, the supply is kept and the other work registers are empty again; every
  register outside G .. G + 4 and D is kept).

  FldAt, e_fld, fld_run.
    * FldAt; fld_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1334
import found.Pnp1326

namespace Found.Pnp1335

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (RdAt rdL hcd')
open Found.Pnp1294 (CopyAt copy_run)
open Found.Pnp1325 (nb)
open Found.Pnp1334 (rd_runP)
open Found.Pnp1326 (len_ones1)

structure FldAt (q : List IIns) (o k G D : Nat) : Prop where
  cp : CopyAt q o G (G + 1) (G + 2) (o + 12)
  rd : RdAt q (o + 12) k (G + 3) D (G + 1) (G + 4)

theorem e_fld (N1 N2 P Q w : Nat) (h1 : N1 <= 7 * w + 2) (h2 : N2 + P <= 14 * w + 1 + Q) :
    N1 + N2 + P <= 21 * w + 3 + Q := by
  have e : N1 + N2 + P = N1 + (N2 + P) := by lib_nat
  have f : 21 * w + 3 + Q = 7 * w + 2 + (14 * w + 1 + Q) := by lib_nat
  rw [e, f]; exact Nat.add_le_add h1 h2

/-- One field of the witness into register D. -/
theorem fld_run (xs : List (List Bool)) (q : List IIns) (o k G D : Nat) (he : FldAt q o k G D)
    (hD : forall j, j <= 4 -> Nat.beq D (G + j) = false)
    (w : Nat) (l acc : List Bool) (x : Nat -> List Bool)
    (h0 : x (G + 0) = onesL w) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = l)
    (h4 : x (G + 4) = []) (hd : x D = acc) :
    Exists fun N => Exists fun y => N + 6 * ones (y (G + 3)) <= 21 * w + 3 + 6 * ones l /\
      IRuns xs q N o x (o + 25) y /\ y (G + 0) = onesL w /\ y (G + 1) = [] /\ y (G + 2) = [] /\
      binV (y (G + 3)) = binV l + w /\ y (G + 4) = [] /\ y D = rdL xs k (binV l) w acc /\
      (forall i, (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false -> y i = x i) /\
      (y (G + 3)).length <= l.length + w := by
  have DG : forall j, j <= 4 -> Nat.beq (G + j) D = false := fun j hj => hcd' _ _ (hD j hj)
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o (G + 0) (G + 1) (G + 2) (o + 12) he.cp
    (nb G 0 2 rfl) (nb G 1 2 rfl) (nb G 0 1 rfl) (nb G 1 0 rfl) (nb G 2 0 rfl) (onesL w) [] x h0 h1 h2
  rw [len_ones1] at b1
  have y1c : y1 (G + 1) = onesL w := by rw [c1]; exact Found.Pnp1294.app_nil2 _
  have y1p : y1 (G + 3) = l := by rw [k1 _ (nb G 3 0 rfl) (nb G 3 1 rfl) (nb G 3 2 rfl)]; exact h3
  have y1t : y1 (G + 4) = [] := by rw [k1 _ (nb G 4 0 rfl) (nb G 4 1 rfl) (nb G 4 2 rfl)]; exact h4
  have y1d : y1 D = acc := by
    rw [k1 _ (hD 0 (Nat.zero_le _)) (hD 1 (Nat.le_of_ble_eq_true rfl)) (hD 2 (Nat.le_of_ble_eq_true rfl))]; exact hd
  obtain ⟨N2, y, b2, R2, yc, yp, yt, yd, yk, yl⟩ := rd_runP xs q (o + 12) k (G + 3) D (G + 1) (G + 4) he.rd
    (nb G 3 4 rfl) (hD 3 (Nat.le_of_ble_eq_true rfl)) (hD 4 (Nat.le_refl 4)) (hD 1 (Nat.le_of_ble_eq_true rfl))
    (nb G 3 1 rfl) (nb G 4 1 rfl) (DG 4 (Nat.le_refl 4)) (DG 3 (Nat.le_of_ble_eq_true rfl)) (nb G 1 3 rfl) (nb G 1 4 rfl)
    w y1 l acc y1c y1p y1t y1d
  refine ⟨N1 + N2, y, e_fld N1 N2 _ _ w b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, yc, ?_, yp, yt, yd, ?_, yl⟩
  · rw [yk _ (nb G 0 1 rfl) (nb G 0 3 rfl) (nb G 0 4 rfl) (DG 0 (Nat.zero_le _))]; exact a1
  · rw [yk _ (nb G 2 1 rfl) (nb G 2 3 rfl) (nb G 2 4 rfl) (DG 2 (Nat.le_of_ble_eq_true rfl))]; exact t1
  · intro i hi hiD
    rw [yk i (hi 1 (Nat.le_of_ble_eq_true rfl)) (hi 3 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_refl 4)) hiD,
      k1 i (hi 0 (Nat.zero_le _)) (hi 1 (Nat.le_of_ble_eq_true rfl)) (hi 2 (Nat.le_of_ble_eq_true rfl))]

end Found.Pnp1335

#print axioms Found.Pnp1335.e_fld
#print axioms Found.Pnp1335.fld_run

/-
  T330 piece 1428. found/Pnp1428 -- one record: the window record check and the load from the same
  record position (route (a)-2, step (viii), PNP_MAP note 91 progress 86): the record of register r in
  a block is the eight fields k0, n1, k1, n2, D0, D1, g, g3 of width W at position l. The load of
  Pnp1359 works on R .. R + 23 and reads the first four fields at its position register R + 16; the
  window record check of Pnp1427 works on V = R + 24 .. R + 91 and reads all eight at V + 66. RecWinAt:
  copy R + 16 onto V + 66, run the cleaned window record check, run the load, then empty R + 16, copy
  V + 66 (now l + 8 W) back onto R + 16 and empty V + 66. wAcc is the answer of the window record
  check, wTg_acc its target in Bool form. recwin_run: the run ends at the no label unless both the
  window check and the load accept; then r holds the load's decode, the record position is l + 8 W,
  the work registers of both parts are ready for the next record, and every register below R or from
  R + 92 on, other than r and its counters, is kept).

  wAcc, RecWinAt; wTg_acc, recwin_run.
    * wAcc, RecWinAt; recwin_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1427
import found.Pnp1359

namespace Found.Pnp1428

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA app_nil2 CopyAt copy_run)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1325 (nb)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab ab_be)
open Found.Pnp1326 (be_lt)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1357 (fixC fldC)
open Found.Pnp1359 (RecAtC rec_runC okRC lstC)
open Found.Pnp1410 (winZ)
open Found.Pnp1424 (fW wTg WinOut)
open Found.Pnp1427 (WinRecCAt wTgC WinOutC winrecC_run)
open Found.Pnp70 (bsel)
open Found.Pnp861 (ClrAt clr_run)

/-- The answer of the window record check. -/
def wAcc (xs : List (List Bool)) (k s W : Nat) (p l : List Bool) (ps0 ps1 ps2 c0 c1 h : List Bool) : Bool :=
  match fixC (rdL xs k (binV (rA c0 p)) W []), fixC (rdL xs k (binV (rA c1 p)) W []) with
  | some f0, some f1 => winZ (rdL xs k (binV (rA c0 p)) W []) (fW xs k l W 4) (rdL xs k (binV (rA c1 p)) W [])
      (fW xs k l W 5) (rdL xs k (binV (rA ps0 p)) s []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA h f0)) W []) (rdL xs k (binV (rA h f1)) W [])
      (fW xs k l W 0) (fW xs k l W 2) (fW xs k l W 1) (fW xs k l W 3) (fW xs k l W 6) (fW xs k l W 7)
      (rdL xs k (binV (rA ps2 p)) W [])
  | some _, none => false
  | none, some _ => false
  | none, none => false

theorem wTg_acc (xs : List (List Bool)) (k Y Nn s W : Nat) (p l : List Bool) (ps0 ps1 ps2 c0 c1 h : List Bool) :
    wTg xs k Y Nn s W p l ps0 ps1 ps2 c0 c1 h = bsel (wAcc xs k s W p l ps0 ps1 ps2 c0 c1 h) Y Nn := by
  unfold wTg wAcc
  cases fixC (rdL xs k (binV (rA c0 p)) W []) with
  | none => cases fixC (rdL xs k (binV (rA c1 p)) W []) with
    | none => rfl
    | some _ => rfl
  | some f0 => cases fixC (rdL xs k (binV (rA c1 p)) W []) with
    | none => rfl
    | some f1 =>
      show bsel (winZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Y Nn = bsel (winZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Y Nn
      rfl

structure RecWinAt (q : List IIns) (o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 b5 Nn : Nat)
    (psC0 psC1 ps ps0 ps1 ps2 h : List Bool) : Prop where
  cp : CopyAt q o (R + 16) (R + 24 + 66) (R + 24 + 64) b1
  wr : WinRecCAt q b1 k (R + 24) e1 e2 Y Nn ps0 ps1 ps2 psC0 psC1 h
  rc : RecAtC q (Y + 47) k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b2 Nn psC0 psC1 ps
  c16 : ClrAt q b2 (R + 16) b3
  cb : CopyAt q b3 (R + 24 + 66) (R + 16) (R + 24 + 64) b4
  c66 : ClrAt q b4 (R + 24 + 66) b5

theorem vgt (R c : Nat) : Nat.beq (R + 24 + c) (R + 16) = false :=
  nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 16 < 24) R) (Nat.le_add_right _ c))

theorem vne (R c d : Nat) (h : Nat.beq c d = false) : Nat.beq (R + 24 + c) (R + 24 + d) = false := nb (R + 24) c d h

theorem lowV (R c i : Nat) (h : i < R + 24) : Nat.beq i (R + 24 + c) = false :=
  nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ c))

/-- One record: the window record check and the load from the same record position. -/
theorem recwin_run (xs : List (List Bool)) (q : List IIns)
    (o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 b5 Nn : Nat)
    (psC0 psC1 ps ps0 ps1 ps2 h : List Bool)
    (he : RecWinAt q o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 b5 Nn psC0 psC1 ps ps0 ps1 ps2 h)
    (hYN : Nat.beq (Y + 47) Nn = false) (hr : r < T) (hR : 3 * T + 1 <= R) (s W m : Nat) (l jv : List Bool)
    (x : Nat -> List Bool)
    (h0 : x (R + 0) = []) (h1 : x (R + 1) = []) (h2 : x (R + 2) = []) (h3 : x (R + 3) = [])
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (h12 : x (R + 12) = onesL m) (j0 : x (R + 13) = onesL W) (j1 : x (R + 14) = []) (j2 : x (R + 15) = [])
    (j3 : x (R + 16) = l) (j4 : x (R + 17) = []) (jS : x (R + 18) = onesL W)
    (q1 : x (R + 19) = []) (q2 : x (R + 20) = []) (q3 : x (R + 21) = []) (q4 : x (R + 22) = [])
    (hJ : x (R + 23) = jv) (hx : x r = []) (hA : x (Ab T r) = []) (hB : x (Be T r) = [])
    (v1 : x (R + 24 + 1) = []) (v2 : x (R + 24 + 2) = []) (v3 : x (R + 24 + 3) = []) (v4 : x (R + 24 + 4) = [])
    (v5 : x (R + 24 + 5) = onesL W) (v6 : x (R + 24 + 6) = jv) (v7 : x (R + 24 + 7) = []) (v8 : x (R + 24 + 8) = [])
    (v9 : x (R + 24 + 9) = []) (v10 : x (R + 24 + 10) = []) (v11 : x (R + 24 + 11) = []) (v12 : x (R + 24 + 12) = onesL s)
    (v13 : x (R + 24 + 13) = []) (v14 : x (R + 24 + 14) = []) (v15 : x (R + 24 + 15) = [])
    (vB : forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> x (R + 24 + c) = [])
    (w0 : x (R + 24 + 63) = onesL W) (w1 : x (R + 24 + 64) = []) (w2 : x (R + 24 + 65) = []) (w3 : x (R + 24 + 66) = [])
    (w4 : x (R + 24 + 67) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (wAcc xs k s W jv l ps0 ps1 ps2 psC0 psC1 h) (bsel (okRC xs k W psC0 psC1 ps jv) b5 Nn) Nn) y /\
      (wAcc xs k s W jv l ps0 ps1 ps2 psC0 psC1 h = true -> okRC xs k W psC0 psC1 ps jv = true ->
        y r = rA (decL (binV (fW xs k l W 3)) (dropC (binV (fW xs k l W 2)) (decC (lstC xs k W psC1 ps jv))))
          (rA (decL (binV (fW xs k l W 1)) (dropC (binV (fW xs k l W 0)) (decC (lstC xs k W psC0 ps jv)))) []) /\
        Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\ binV (y (R + 16)) = binV l + 8 * W /\
        y (R + 12) = onesL m /\ y (R + 13) = onesL W /\ y (R + 18) = onesL W /\
        y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 17) = [] /\ (forall j, j <= 11 -> y (R + j) = []) /\
        y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 21) = [] /\ y (R + 22) = [] /\ y (R + 23) = jv /\
        y (R + 24 + 5) = onesL W /\ y (R + 24 + 6) = jv /\ y (R + 24 + 12) = onesL s /\
        (forall c, Nat.ble 1 c = true -> Nat.ble (c + 1) 16 = true -> Nat.beq c 5 = false -> Nat.beq c 6 = false ->
          Nat.beq c 12 = false -> y (R + 24 + c) = []) /\
        (forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> y (R + 24 + c) = []) /\
        y (R + 24 + 63) = onesL W /\ y (R + 24 + 64) = [] /\ y (R + 24 + 65) = [] /\ y (R + 24 + 66) = [] /\
        y (R + 24 + 67) = [] /\
        (forall i, (i < R \/ R + 92 <= i) -> Nat.beq i r = false -> Nat.beq i (Ab T r) = false ->
          Nat.beq i (Be T r) = false -> y i = x i)) := by
  have bR : Be T r < R := be_lt T r R hr hR
  have aR : Ab T r < R := Nat.lt_trans (ab_be T r r hr) bR
  have rR : r < R := Nat.lt_trans (lt_ab T r r hr) aR
  -- 1. copy the record position onto V + 66
  obtain ⟨N1, y1, _, R1, c1a, c1b, c1t, c1k⟩ := copy_run xs q o (R + 16) (R + 24 + 66) (R + 24 + 64) b1 he.cp
    (Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 16 < 24) R) (Nat.le_add_right _ 64)))
    (vne R 66 64 rfl)
    (Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 16 < 24) R) (Nat.le_add_right _ 66)))
    (vgt R 66) (vgt R 64) l [] x j3 w3 w1
  have K1 : forall i, Nat.beq i (R + 16) = false -> Nat.beq i (R + 24 + 66) = false -> Nat.beq i (R + 24 + 64) = false ->
      y1 i = x i := c1k
  have K1v : forall c, Nat.beq c 64 = false -> Nat.beq c 66 = false -> y1 (R + 24 + c) = x (R + 24 + c) := fun c a b =>
    K1 _ (vgt R c) (vne R c 66 b) (vne R c 64 a)
  have K1l : forall i, i < R + 16 -> y1 i = x i := fun i hi =>
    K1 i (nb_lt _ _ hi) (lowV R 66 i (Nat.lt_trans hi (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 16 < 24) R)))
      (lowV R 64 i (Nat.lt_trans hi (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl : 16 < 24) R)))
  have K1m : forall c, 16 < c -> c < 24 -> y1 (R + c) = x (R + c) := fun c a b =>
    K1 _ (nb_gt _ _ (Nat.add_lt_add_left a R)) (lowV R 66 _ (Nat.add_lt_add_left b R)) (lowV R 64 _ (Nat.add_lt_add_left b R))
  have l24 : forall c, c < 24 -> R + c < R + 24 := fun c hc => Nat.add_lt_add_left hc R
  -- 2. the cleaned window record check on V = R + 24
  obtain ⟨N2, y2, R2, O2⟩ := winrecC_run xs q b1 k (R + 24) e1 e2 Y Nn ps0 ps1 ps2 psC0 psC1 h he.wr hYN s W jv l y1
    ((K1v 1 rfl rfl).trans v1) ((K1v 2 rfl rfl).trans v2) ((K1v 3 rfl rfl).trans v3) ((K1v 4 rfl rfl).trans v4)
    ((K1v 5 rfl rfl).trans v5) ((K1v 6 rfl rfl).trans v6) ((K1v 7 rfl rfl).trans v7) ((K1v 8 rfl rfl).trans v8)
    ((K1v 9 rfl rfl).trans v9) ((K1v 10 rfl rfl).trans v10) ((K1v 11 rfl rfl).trans v11) ((K1v 12 rfl rfl).trans v12)
    ((K1v 13 rfl rfl).trans v13) ((K1v 14 rfl rfl).trans v14) ((K1v 15 rfl rfl).trans v15)
    (fun c a b => (K1v c (nb_lt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl : 63 < 64)))
      (nb_lt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl : 63 < 66)))).trans (vB c a b))
    ((K1v 63 rfl rfl).trans w0) c1t ((K1v 65 rfl rfl).trans w2) (c1b.trans (app_nil2 l)) ((K1v 67 rfl rfl).trans w4)
  have R2' : IRuns xs q N2 b1 y1 (bsel (wAcc xs k s W jv l ps0 ps1 ps2 psC0 psC1 h) (Y + 47) Nn) y2 := by
    rw [<- wTg_acc]; exact R2
  cases hw : wAcc xs k s W jv l ps0 ps1 ps2 psC0 psC1 h with
  | false =>
    rw [hw] at R2'
    exact ⟨_, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2', fun h' => nomatch h'⟩
  | true =>
    rw [hw] at R2'
    have WO := O2 (by show wTg xs k (Y + 47) Nn s W jv l ps0 ps1 ps2 psC0 psC1 h = Y + 47; rw [wTg_acc, hw]; rfl)
    have K2l : forall i, i < R + 24 -> y2 i = y1 i := fun i hi => WO.o.fr i (Or.inl hi)
    have X : forall c, c < 24 -> Nat.beq c 16 = false -> y2 (R + c) = x (R + c) := fun c hc h16 => by
      rw [K2l _ (l24 c hc)]
      cases Nat.lt_or_ge c 16 with
      | inl u => exact K1l _ (Nat.add_lt_add_left u R)
      | inr u =>
        cases Nat.eq_or_lt_of_le u with
        | inl e => rw [<- e] at h16; exact Bool.noConfusion h16
        | inr e => exact K1m c e hc
    have Xr : forall i, i < R -> y2 i = x i := fun i hi =>
      (K2l i (Nat.lt_of_lt_of_le hi (Nat.le_add_right R 24))).trans (K1l i (Nat.lt_of_lt_of_le hi (Nat.le_add_right R 16)))
    -- 3. the load
    obtain ⟨N3, y3, _, R3, O3, F3⟩ := rec_runC xs q (Y + 47) k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 b2 Nn
      psC0 psC1 ps he.rc hr hR W W m l jv y2
      ((X 0 (Nat.le_of_ble_eq_true rfl) rfl).trans h0) ((X 1 (Nat.le_of_ble_eq_true rfl) rfl).trans h1)
      ((X 2 (Nat.le_of_ble_eq_true rfl) rfl).trans h2) ((X 3 (Nat.le_of_ble_eq_true rfl) rfl).trans h3)
      ((X 4 (Nat.le_of_ble_eq_true rfl) rfl).trans h4) ((X 5 (Nat.le_of_ble_eq_true rfl) rfl).trans h5)
      ((X 6 (Nat.le_of_ble_eq_true rfl) rfl).trans h6) ((X 7 (Nat.le_of_ble_eq_true rfl) rfl).trans h7)
      ((X 8 (Nat.le_of_ble_eq_true rfl) rfl).trans h8) ((X 9 (Nat.le_of_ble_eq_true rfl) rfl).trans h9)
      ((X 10 (Nat.le_of_ble_eq_true rfl) rfl).trans h10) ((X 11 (Nat.le_of_ble_eq_true rfl) rfl).trans h11)
      ((X 12 (Nat.le_of_ble_eq_true rfl) rfl).trans h12) ((X 13 (Nat.le_of_ble_eq_true rfl) rfl).trans j0)
      ((X 14 (Nat.le_of_ble_eq_true rfl) rfl).trans j1) ((X 15 (Nat.le_of_ble_eq_true rfl) rfl).trans j2)
      ((K2l _ (l24 16 (Nat.le_of_ble_eq_true rfl))).trans c1a) ((X 17 (Nat.le_of_ble_eq_true rfl) rfl).trans j4)
      ((X 18 (Nat.le_of_ble_eq_true rfl) rfl).trans jS)
      ((X 19 (Nat.le_of_ble_eq_true rfl) rfl).trans q1) ((X 20 (Nat.le_of_ble_eq_true rfl) rfl).trans q2)
      ((X 21 (Nat.le_of_ble_eq_true rfl) rfl).trans q3) ((X 22 (Nat.le_of_ble_eq_true rfl) rfl).trans q4)
      ((X 23 (Nat.le_of_ble_eq_true rfl) rfl).trans hJ) ((Xr r rR).trans hx) ((Xr _ aR).trans hA) ((Xr _ bR).trans hB)
    have hiR : forall i, R + 23 <= i -> forall j, j <= 22 -> Nat.beq i (R + j) = false := fun i hi j hj =>
      nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) R) hi)
    have F3V : forall c, y3 (R + 24 + c) = y2 (R + 24 + c) := fun c =>
      F3 _ (hiR _ (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 23) R) (Nat.le_add_right _ c)))
        (nb_gt _ _ (Nat.lt_of_lt_of_le rR (Nat.le_trans (Nat.le_add_right R 24) (Nat.le_add_right _ c))))
        (nb_gt _ _ (Nat.lt_of_lt_of_le aR (Nat.le_trans (Nat.le_add_right R 24) (Nat.le_add_right _ c))))
        (nb_gt _ _ (Nat.lt_of_lt_of_le bR (Nat.le_trans (Nat.le_add_right R 24) (Nat.le_add_right _ c))))
    cases hk : okRC xs k W psC0 psC1 ps jv with
    | false =>
      rw [hk] at R3
      exact ⟨_, y3, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2' R3), fun _ h' => nomatch h'⟩
    | true =>
      rw [hk] at R3
      obtain ⟨dr, cn, p12, p16, p13, p18, p14, p15, p17, pj, p19, p20, p21, p22⟩ := O3 hk
      -- 4. empty R + 16, copy V + 66 back, empty V + 66
      obtain ⟨y4, R4, z16, k4⟩ := clr_run xs q b2 (R + 16) b3 he.c16 (y3 (R + 16)) y3 rfl
      have g66 : y4 (R + 24 + 66) = y2 (R + 24 + 66) := (k4 _ (vgt R 66)).trans (F3V 66)
      have g64 : y4 (R + 24 + 64) = [] := ((k4 _ (vgt R 64)).trans (F3V 64)).trans WO.o.g1
      obtain ⟨N5, y5, _, R5, c5a, c5b, c5t, c5k⟩ := copy_run xs q b3 (R + 24 + 66) (R + 16) (R + 24 + 64) b4 he.cb
        (vne R 66 64 rfl) (lowV R 64 _ (l24 16 (Nat.le_of_ble_eq_true rfl))) (vgt R 66)
        (lowV R 66 _ (l24 16 (Nat.le_of_ble_eq_true rfl))) (vne R 64 66 rfl) (y2 (R + 24 + 66)) [] y4 g66 z16 g64
      obtain ⟨y6, R6, z66, k6⟩ := clr_run xs q b4 (R + 24 + 66) b5 he.c66 (y5 (R + 24 + 66)) y5 rfl
      have F456 : forall i, Nat.beq i (R + 16) = false -> Nat.beq i (R + 24 + 66) = false ->
          Nat.beq i (R + 24 + 64) = false -> y6 i = y3 i := fun i a b c => by
        rw [k6 i b, c5k i b a c, k4 i a]
      have FR : forall c, c < 24 -> Nat.beq c 16 = false -> y6 (R + c) = y3 (R + c) := fun c hc h16 =>
        F456 _ (nb R c 16 h16) (lowV R 66 _ (l24 c hc)) (lowV R 64 _ (l24 c hc))
      have FV : forall c, Nat.beq c 64 = false -> Nat.beq c 66 = false -> y6 (R + 24 + c) = y2 (R + 24 + c) := fun c a b =>
        (F456 _ (vgt R c) (vne R c 66 b) (vne R c 64 a)).trans (F3V c)
      have Fl : forall i, i < R -> y6 i = y3 i := fun i hi =>
        F456 i (nb_lt _ _ (Nat.lt_of_lt_of_le hi (Nat.le_add_right R 16)))
          (lowV R 66 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right R 24))) (lowV R 64 i (Nat.lt_of_lt_of_le hi (Nat.le_add_right R 24)))
      have p16' : binV (y6 (R + 16)) = binV l + 8 * W := by
        rw [k6 _ (lowV R 66 _ (l24 16 (Nat.le_of_ble_eq_true rfl))), c5b, app_nil2]; exact WO.o.g3
      refine ⟨_, y6, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2'
        (iruns_seq xs q _ _ _ _ _ _ _ _ R3 (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 R6)))),
        fun _ _ => ?_⟩
      have outB : forall i c, c < 92 -> (i < R \/ R + 92 <= i) -> Nat.beq i (R + c) = false := fun i c hc hi => by
        cases hi with
        | inl u => exact nb_lt _ _ (Nat.lt_of_lt_of_le u (Nat.le_add_right R c))
        | inr u => exact nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) u)
      have c24 : forall c, c <= 23 -> c < 24 := fun c hc => Nat.lt_succ_of_le hc
      have y23 : y3 (R + 23) = jv := (F3 _ (hiR _ (Nat.le_refl _)) (nb_gt _ _ (Nat.lt_of_lt_of_le rR (Nat.le_add_right R 23)))
        (nb_gt _ _ (Nat.lt_of_lt_of_le aR (Nat.le_add_right R 23))) (nb_gt _ _ (Nat.lt_of_lt_of_le bR (Nat.le_add_right R 23)))).trans
        ((X 23 (Nat.le_of_ble_eq_true rfl) rfl).trans hJ)
      have b64 : forall c, Nat.ble (c + 1) 63 = true -> Nat.beq c 64 = false /\ Nat.beq c 66 = false := fun c b =>
        ⟨nb_lt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl : 63 < 64)),
         nb_lt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl : 63 < 66))⟩
      have b16 : forall c, Nat.ble (c + 1) 16 = true -> Nat.ble (c + 1) 63 = true := fun c b =>
        Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl : 16 <= 63))
      refine ⟨(Fl r rR).trans dr, by rw [Fl r rR, Fl _ aR, Fl _ bR]; exact cn, p16',
        (FR 12 (Nat.le_of_ble_eq_true rfl) rfl).trans p12, (FR 13 (Nat.le_of_ble_eq_true rfl) rfl).trans p13,
        (FR 18 (Nat.le_of_ble_eq_true rfl) rfl).trans p18, (FR 14 (Nat.le_of_ble_eq_true rfl) rfl).trans p14,
        (FR 15 (Nat.le_of_ble_eq_true rfl) rfl).trans p15, (FR 17 (Nat.le_of_ble_eq_true rfl) rfl).trans p17,
        fun j hj => (FR j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl : 11 < 24))
          (nb_lt _ _ (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl : 11 < 16)))).trans (pj j hj),
        (FR 19 (Nat.le_of_ble_eq_true rfl) rfl).trans p19, (FR 20 (Nat.le_of_ble_eq_true rfl) rfl).trans p20,
        (FR 21 (Nat.le_of_ble_eq_true rfl) rfl).trans p21, (FR 22 (Nat.le_of_ble_eq_true rfl) rfl).trans p22,
        (FR 23 (Nat.le_of_ble_eq_true rfl) rfl).trans y23,
        (FV 5 rfl rfl).trans WO.o.s5, (FV 6 rfl rfl).trans WO.o.s6, (FV 12 rfl rfl).trans WO.o.s12,
        fun c a b d e f => (FV c (b64 c (b16 c b)).1 (b64 c (b16 c b)).2).trans (WO.o.lo c a b d e f),
        fun c a b => (FV c (b64 c b).1 (b64 c b).2).trans (WO.e c a b),
        (FV 63 rfl rfl).trans WO.o.g0, (k6 _ (vne R 64 66 rfl)).trans c5t, (FV 65 rfl rfl).trans WO.o.g2, z66,
        (FV 67 rfl rfl).trans WO.o.g4, fun i hi a b c => ?_⟩
      have u16 := outB i 16 (Nat.le_of_ble_eq_true rfl) hi
      have u66 : Nat.beq i (R + 24 + 66) = false := outB i 90 (Nat.le_of_ble_eq_true rfl) hi
      have u64 : Nat.beq i (R + 24 + 64) = false := outB i 88 (Nat.le_of_ble_eq_true rfl) hi
      have hi24 : i < R + 24 \/ R + 24 + 68 <= i := by
        cases hi with
        | inl u => exact Or.inl (Nat.lt_of_lt_of_le u (Nat.le_add_right R 24))
        | inr u => exact Or.inr u
      rw [F456 i u16 u66 u64, F3 i (fun j hj => outB i j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl : 22 < 92)) hi) a b c,
        WO.o.fr i hi24]
      exact K1 i u16 u66 u64

end Found.Pnp1428

#print axioms Found.Pnp1428.wTg_acc
#print axioms Found.Pnp1428.vgt
#print axioms Found.Pnp1428.vne
#print axioms Found.Pnp1428.lowV
#print axioms Found.Pnp1428.recwin_run

/-
  T330 piece 1430. found/Pnp1430 -- one record step between ready states (route (a)-2, step (viii),
  PNP_MAP note 91 progress 87): Ready R T W m s jv x P collects the state of the work registers of
  Pnp1428 between records (both parts emptied, the supplies, the node number jv on R + 23 and V + 6,
  the record position of value P on R + 16). fN, wAccN, decN are fW, wAcc and the load's decode in
  terms of the position value. rec_step: from a ready state at P, with r, Ab T r and Be T r empty,
  the record of register r ends at the no label unless wAccN and okRC hold; then r holds decN P, its
  counters fit, the state is ready at P + 8 W, and every register below R or from R + 92 on other than
  r and its counters is kept).

  fN, wAccN, decN, Ready; wAcc_N, rec_step.
    * Ready; rec_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1428

namespace Found.Pnp1430

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt)
open Found.Pnp1338 (decC)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (okRC lstC)
open Found.Pnp1410 (winZ)
open Found.Pnp1424 (fW)
open Found.Pnp1428 (wAcc RecWinAt recwin_run)
open Found.Pnp70 (bsel)

/-- Field j of the record at position value P. -/
def fN (xs : List (List Bool)) (k P W j : Nat) : List Bool := rdL xs k (P + j * W) W []

/-- The answer of the window record check at position value P. -/
def wAccN (xs : List (List Bool)) (k s W : Nat) (p : List Bool) (P : Nat) (ps0 ps1 ps2 c0 c1 h : List Bool) : Bool :=
  match fixC (rdL xs k (binV (rA c0 p)) W []), fixC (rdL xs k (binV (rA c1 p)) W []) with
  | some f0, some f1 => winZ (rdL xs k (binV (rA c0 p)) W []) (fN xs k P W 4) (rdL xs k (binV (rA c1 p)) W [])
      (fN xs k P W 5) (rdL xs k (binV (rA ps0 p)) s []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA h f0)) W []) (rdL xs k (binV (rA h f1)) W [])
      (fN xs k P W 0) (fN xs k P W 2) (fN xs k P W 1) (fN xs k P W 3) (fN xs k P W 6) (fN xs k P W 7)
      (rdL xs k (binV (rA ps2 p)) W [])
  | some _, none => false
  | none, some _ => false
  | none, none => false

/-- The decode the load leaves in its register. -/
def decN (xs : List (List Bool)) (k P W : Nat) (psC0 psC1 ps jv : List Bool) : List Bool :=
  rA (decL (binV (fN xs k P W 3)) (dropC (binV (fN xs k P W 2)) (decC (lstC xs k W psC1 ps jv))))
    (rA (decL (binV (fN xs k P W 1)) (dropC (binV (fN xs k P W 0)) (decC (lstC xs k W psC0 ps jv)))) [])

theorem wAcc_N (xs : List (List Bool)) (k s W : Nat) (p l : List Bool) (ps0 ps1 ps2 c0 c1 h : List Bool) :
    wAcc xs k s W p l ps0 ps1 ps2 c0 c1 h = wAccN xs k s W p (binV l) ps0 ps1 ps2 c0 c1 h := rfl

/-- The state of the work registers between records. -/
structure Ready (R W m s : Nat) (jv : List Bool) (x : Nat -> List Bool) (P : Nat) : Prop where
  z : forall j, j <= 11 -> x (R + j) = []
  m12 : x (R + 12) = onesL m
  w13 : x (R + 13) = onesL W
  z14 : x (R + 14) = []
  z15 : x (R + 15) = []
  pos : binV (x (R + 16)) = P
  z17 : x (R + 17) = []
  w18 : x (R + 18) = onesL W
  z19 : x (R + 19) = []
  z20 : x (R + 20) = []
  z21 : x (R + 21) = []
  z22 : x (R + 22) = []
  j23 : x (R + 23) = jv
  v5 : x (R + 24 + 5) = onesL W
  v6 : x (R + 24 + 6) = jv
  v12 : x (R + 24 + 12) = onesL s
  lo : forall c, Nat.ble 1 c = true -> Nat.ble (c + 1) 16 = true -> Nat.beq c 5 = false -> Nat.beq c 6 = false ->
    Nat.beq c 12 = false -> x (R + 24 + c) = []
  mid : forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> x (R + 24 + c) = []
  g63 : x (R + 24 + 63) = onesL W
  g64 : x (R + 24 + 64) = []
  g65 : x (R + 24 + 65) = []
  g66 : x (R + 24 + 66) = []
  g67 : x (R + 24 + 67) = []

theorem rec_step (xs : List (List Bool)) (q : List IIns)
    (o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 b5 Nn : Nat)
    (psC0 psC1 ps ps0 ps1 ps2 h : List Bool)
    (he : RecWinAt q o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 b5 Nn psC0 psC1 ps ps0 ps1 ps2 h)
    (hYN : Nat.beq (Y + 47) Nn = false) (hr : r < T) (hR : 3 * T + 1 <= R) (s W m P : Nat) (jv : List Bool)
    (x : Nat -> List Bool) (rd : Ready R W m s jv x P) (hx : x r = []) (hA : x (Ab T r) = []) (hB : x (Be T r) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (wAccN xs k s W jv P ps0 ps1 ps2 psC0 psC1 h) (bsel (okRC xs k W psC0 psC1 ps jv) b5 Nn) Nn) y /\
      (wAccN xs k s W jv P ps0 ps1 ps2 psC0 psC1 h = true -> okRC xs k W psC0 psC1 ps jv = true ->
        y r = decN xs k P W psC0 psC1 ps jv /\ Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\ Ready R W m s jv y (P + 8 * W) /\
        (forall i, (i < R \/ R + 92 <= i) -> Nat.beq i r = false -> Nat.beq i (Ab T r) = false ->
          Nat.beq i (Be T r) = false -> y i = x i)) := by
  obtain ⟨N, y, Ry, Oy⟩ := recwin_run xs q o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e1 e2 Y b1 b2 b3 b4 b5 Nn
    psC0 psC1 ps ps0 ps1 ps2 h he hYN hr hR s W m (x (R + 16)) jv x
    (rd.z 0 (Nat.zero_le _)) (rd.z 1 (Nat.le_of_ble_eq_true rfl)) (rd.z 2 (Nat.le_of_ble_eq_true rfl))
    (rd.z 3 (Nat.le_of_ble_eq_true rfl)) (rd.z 4 (Nat.le_of_ble_eq_true rfl)) (rd.z 5 (Nat.le_of_ble_eq_true rfl))
    (rd.z 6 (Nat.le_of_ble_eq_true rfl)) (rd.z 7 (Nat.le_of_ble_eq_true rfl)) (rd.z 8 (Nat.le_of_ble_eq_true rfl))
    (rd.z 9 (Nat.le_of_ble_eq_true rfl)) (rd.z 10 (Nat.le_of_ble_eq_true rfl)) (rd.z 11 (Nat.le_refl 11))
    rd.m12 rd.w13 rd.z14 rd.z15 rfl rd.z17 rd.w18 rd.z19 rd.z20 rd.z21 rd.z22 rd.j23 hx hA hB
    (rd.lo 1 rfl rfl rfl rfl rfl) (rd.lo 2 rfl rfl rfl rfl rfl) (rd.lo 3 rfl rfl rfl rfl rfl) (rd.lo 4 rfl rfl rfl rfl rfl)
    rd.v5 rd.v6 (rd.lo 7 rfl rfl rfl rfl rfl) (rd.lo 8 rfl rfl rfl rfl rfl) (rd.lo 9 rfl rfl rfl rfl rfl)
    (rd.lo 10 rfl rfl rfl rfl rfl) (rd.lo 11 rfl rfl rfl rfl rfl) rd.v12 (rd.lo 13 rfl rfl rfl rfl rfl)
    (rd.lo 14 rfl rfl rfl rfl rfl) (rd.lo 15 rfl rfl rfl rfl rfl) rd.mid rd.g63 rd.g64 rd.g65 rd.g66 rd.g67
  rw [wAcc_N, rd.pos] at Ry Oy
  refine ⟨N, y, Ry, fun ha hk => ?_⟩
  obtain ⟨dr, cn, p16, p12, p13, p18, p14, p15, p17, pj, p19, p20, p21, p22, p23, s5, s6, s12, lo, mid, g63, g64, g65,
    g66, g67, fr⟩ := Oy ha hk
  refine ⟨?_, cn, ?_, fr⟩
  · rw [dr]; unfold decN fN fW; rw [rd.pos]
  · exact ⟨pj, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, s5, s6, s12, lo, mid, g63, g64, g65, g66, g67⟩

end Found.Pnp1430

#print axioms Found.Pnp1430.wAcc_N
#print axioms Found.Pnp1430.rec_step

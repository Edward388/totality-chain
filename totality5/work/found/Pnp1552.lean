/-
  T330 piece 1552. found/Pnp1552 -- the acceptance check run (route (a)-2, PNP_MAP note 91 progress
  185, step (c2-d)): AccAt loads the accepting pc a into the empty register u (OnesK, Pnp1551) and
  then compares it with the pc cell of the node in P (PcEqAt, Pnp1501). acc_run: the run from o ends
  at Y when the pc cell holds a and at Nn otherwise, with the registers of the pc compare as in
  pceq_run; acc_ok: when it ends at Y, the acceptance test accPc a holds on the table value of the
  last node N = j + 1 whose node bits were in P (acc_sound, Pnp1550).

  AccAt; app_nil', acc_run, acc_ok.
    * acc_run, acc_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1551
import found.Pnp1550

namespace Found.Pnp1552

open Found.Pnp20 (upd)
open Found.Pnp70 (bsel)
open Found.Pnp774 (IIns binV)
open Found.Pnp779 (onesL)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1353 (eqB)
open Found.Pnp1501 (PcEqAt)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1549 (accPc)

/-- Load the accepting pc, then compare with the pc cell. -/
structure AccAt (q : List IIns) (o a k S G P D t m v u a1 a2 Y Nn : Nat) (ps : List Bool) : Prop where
  ld : Found.Pnp1551.OnesK q o u a
  cmp : PcEqAt q (o + a) k S G P D t m v u a1 a2 Y Nn ps

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | c :: l => by show c :: (l ++ []) = c :: l; rw [app_nil' l]

/-- The run of the acceptance check. -/
theorem acc_run (xs : List (List Bool)) (q : List IIns) (o a k S G P D t m v u a1 a2 Y Nn : Nat) (ps : List Bool)
    (he : AccAt q o a k S G P D t m v u a1 a2 Y Nn ps)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (hd4 : Found.Pnp1323.Dist4 D t m v)
    (hT : forall i, i = t \/ i = m \/ i = v \/ i = u ->
      (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) /\ Nat.beq i S = false /\ Nat.beq i P = false)
    (huD : Nat.beq u D = false) (hut : Nat.beq u t = false) (hum : Nat.beq u m = false) (huv : Nat.beq u v = false)
    (W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = p) (hd : x D = []) (ht : x t = []) (hm : x m = []) (hv : x v = [])
    (hu : x u = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (eqB (onesL (binV (rdL xs k (binV (rA ps p)) W []))) (onesL a)) Y Nn) y /\
      y S = onesL W /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      y P = [] /\ y D = [] /\ y t = [] /\ y v = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i S = false -> Nat.beq i P = false -> Nat.beq i t = false -> Nat.beq i m = false ->
        Nat.beq i v = false -> Nat.beq i u = false -> y i = x i) := by
  obtain ⟨z, R1, zu, fz⟩ := Found.Pnp1551.ones_run xs q u a o he.ld [] x hu
  have Tu := hT u (Or.inr (Or.inr (Or.inr rfl)))
  have e : forall i, Nat.beq u i = false -> z i = x i := fun i h => fz i (hcd' _ _ h)
  have g : forall j, 1 <= j -> j <= 4 -> z (G + j) = x (G + j) := fun j a b => e _ (Tu.1 j a b)
  obtain ⟨N, y, _, R2, _, y0, y1, y2, y3, y4, yP, yD, yt, yv, fy⟩ :=
    Found.Pnp1501.pceq_run xs q (o + a) k S G P D t m v u a1 a2 Y Nn ps he.cmp hD hSD hS hP hPD hPS hd4 hT
      huD hut hum huv W p (onesL a) z ((e S Tu.2.1).trans h0)
      ((g 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)).trans h1)
      ((g 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h2)
      ((g 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h3)
      ((g 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)).trans h4)
      ((e P Tu.2.2).trans hp) ((e D huD).trans hd) ((e t hut).trans ht) ((e m hum).trans hm)
      ((e v huv).trans hv) (zu.trans (app_nil' _))
  exact ⟨a + N, y, iruns_seq xs q a N o (o + a) _ x z y R1 R2, y0, y1, y2, y3, y4, yP, yD, yt, yv,
    fun i a1' a2' a3' a4' a5' a6' a7' a8' => (fy i a1' a2' a3' a4' a5' a6' a7' a8').trans (fz i a8')⟩

/-- Passing the acceptance check gives the acceptance test on the last node. -/
theorem acc_ok (xs : List (List Bool)) (k W nk : Nat) (Ps : Nat -> List Bool) (psPc jv : List Bool)
    (skT : Nat -> List (Prod Nat Nat)) (a j : Nat) (hl : jv.length = W) (hj : binV jv = j + 1)
    (Y Nn : Nat) (hYN : Nat.beq Y Nn = false)
    (h : bsel (eqB (onesL (binV (rdL xs k (binV (rA psPc jv)) W []))) (onesL a)) Y Nn = Y) :
    accPc a (tv xs k W nk Ps (pcTab xs k W psPc) skT (j + 1)) = true := by
  cases hb : eqB (onesL (binV (rdL xs k (binV (rA psPc jv)) W []))) (onesL a) with
  | true => exact Found.Pnp1550.acc_sound xs k W nk Ps psPc jv skT a j hl hj hb
  | false =>
    rw [hb] at h
    have t : Nat.beq Y Nn = true := by
      show Nat.beq Y Nn = true
      rw [<- show Nn = Y from h]; exact Found.Pnp20.beq_refl' Nn
    rw [hYN] at t; exact nomatch t

end Found.Pnp1552

#print axioms Found.Pnp1552.app_nil'
#print axioms Found.Pnp1552.acc_run
#print axioms Found.Pnp1552.acc_ok

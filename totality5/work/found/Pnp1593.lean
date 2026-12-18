/-
  T330 piece 1593. found/Pnp1593 -- one record with its pre-check (route (a)-2, PNP_MAP note 91
  progress 231). rec_stepCo runs the pre-check (co_ready, Pnp1592) and then the record step of register r
  (rec_step, Pnp1430). The run ends at bsel coB (bsel wAccN (bsel okRC b5 Nn) Nn) Nn; when all three hold,
  register r holds the decoded record, the counter of r is set, the state is Ready at the next field
  position P + 8 W, the pre-check block is empty, and every register outside the record window and the
  block other than r and its counter registers is kept.

  low13, rec_stepCo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1592
import found.Pnp1431

namespace Found.Pnp1593

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1339 (fldA)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt)
open Found.Pnp1359 (okRC)
open Found.Pnp1585 (CoPreAt)
open Found.Pnp1586 (CntChk2At)
open Found.Pnp1587 (CoLoadAt)
open Found.Pnp1583 (OffChkAt)
open Found.Pnp1588 (coB)
open Found.Pnp1590 (CoEndAt)
open Found.Pnp1430 (Ready decN wAccN)
open Found.Pnp1428 (RecWinAt)

/-- A register below the record window is outside the field block. -/
theorem low13 (R i j : Nat) (h : i < R) : Nat.beq i (R + 13 + j) = false :=
  Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 13) (Nat.le_add_right _ j)))

theorem rec_stepCo (xs : List (List Bool)) (q : List IIns) (o k R B Nn : Nat)
    (b1 b2 b3 e1 c1 c2 e2 : Nat)
    (a1 f1 a2 f2 a3 f3 Y' Y2 E3 : Nat) (ps0 ps1 ps2 : List Bool)
    (d1 d2 d3 o4 e5 E4 : Nat) (h1 g1 h2 g2 h3 u1 u2 u3 mm : Nat) (qa0 qa1 qa2 : List Bool)
    (r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 : Nat) (h1' g1' h2' g2' h3' u1' u2' u3' mm' : Nat) (psC qb0 qb2 : List Bool)
    (he1 : CoPreAt q o k (R + 13) (B + 8) (B + 9) B b1 b2 b3 e1)
    (he2 : CoLoadAt q e1 (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) (B + 10) (B + 9) c1 c2 e2)
    (he3 : CntChk2At q e2 k (B + 10) a1 f1 a2 f2 a3 f3 (B + 1) Y' Y2 E3 Nn ps0 ps1 ps2)
    (he4 : OffChkAt q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6) (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn
      h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm'
      psC qb0 qa1 qb2)
    (he5 : CoEndAt q E4 B) (hRB : R + 92 <= B)
    (r T x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 w1 w2 Y t1 t2 t3 t4 b5 : Nat)
    (psC0 psC1 ps pr0 pr1 pr2 h : List Bool)
    (hw : RecWinAt q (E4 + 26) k R r T x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 w1 w2 Y t1 t2 t3 t4 b5 Nn
      psC0 psC1 ps pr0 pr1 pr2 h)
    (hYN : Nat.beq (Y + 47) Nn = false) (hr : r < T) (hR : 3 * T + 1 <= R)
    (W m s P : Nat) (jv : List Bool) (x : Nat -> List Bool) (rd : Ready R W m s jv x P)
    (hx : x r = []) (hA : x (Ab T r) = []) (hBe : x (Be T r) = [])
    (hB : forall i, B <= i -> i < B + 26 -> x i = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (coB xs k s W ps0 qa1 (fldA xs k P W 0) (fldA xs k P W 1) jv
        (rdL xs k (binV (rA psC jv)) W []))
        (bsel (wAccN xs k s W jv P pr0 pr1 pr2 psC0 psC1 h) (bsel (okRC xs k W psC0 psC1 ps jv) b5 Nn) Nn) Nn) y /\
      (coB xs k s W ps0 qa1 (fldA xs k P W 0) (fldA xs k P W 1) jv (rdL xs k (binV (rA psC jv)) W []) = true ->
        wAccN xs k s W jv P pr0 pr1 pr2 psC0 psC1 h = true -> okRC xs k W psC0 psC1 ps jv = true ->
        y r = decN xs k P W psC0 psC1 ps jv /\ Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\
        Ready R W m s jv y (P + 8 * W) /\ (forall m, m < 26 -> y (B + m) = []) /\
        (forall i, (i < R \/ R + 92 <= i) -> (i < B \/ B + 26 <= i) -> Nat.beq i r = false ->
          Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y i = x i)) := by
  obtain ⟨N1, y1, R1, fin1⟩ := Found.Pnp1592.co_ready xs q o k R B Nn b1 b2 b3 e1 c1 c2 e2 a1 f1 a2 f2 a3 f3 Y' Y2 E3
    ps0 ps1 ps2 d1 d2 d3 o4 e5 E4 h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3
    h1' g1' h2' g2' h3' u1' u2' u3' mm' psC qb0 qb2 he1 he2 he3 he4 he5 hRB W m s P jv x rd hB
  generalize coB xs k s W ps0 qa1 (fldA xs k P W 0) (fldA xs k P W 1) jv (rdL xs k (binV (rA psC jv)) W []) = c
    at R1 fin1
  cases c with
  | false => exact ⟨N1, y1, R1, fun h => nomatch h⟩
  | true =>
  obtain ⟨rd1, zB, _, fr1⟩ := fin1 rfl
  have R1' : IRuns xs q N1 o x (E4 + 26) y1 := R1
  obtain ⟨rl, al, bl⟩ := Found.Pnp1431.regs_lt T R r hr hR
  have outB : forall i, i < R -> i < B \/ B + 26 <= i := fun i h =>
    Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 92) hRB))
  have keep : forall i, i < R -> y1 i = x i := fun i h => fr1 i (outB i h) (fun j _ => low13 R i j h)
  obtain ⟨N2, y2, R2, fin2⟩ := Found.Pnp1430.rec_step xs q (E4 + 26) k R r T x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    w1 w2 Y t1 t2 t3 t4 b5 Nn psC0 psC1 ps pr0 pr1 pr2 h hw hYN hr hR s W m P jv y1 rd1
    ((keep r rl).trans hx) ((keep _ al).trans hA) ((keep _ bl).trans hBe)
  refine ⟨N1 + N2, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1' R2, fun _ ha hb => ?_⟩
  obtain ⟨d, cn, rd2, fr2⟩ := fin2 ha hb
  refine ⟨d, cn, rd2, fun m hm => ?_, fun i hi hiB ir ia ib => ?_⟩
  · have hm' : R + 92 <= B + m := Nat.le_trans hRB (Nat.le_add_right B m)
    rw [fr2 (B + m) (Or.inr hm') (Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans rl (Nat.lt_of_lt_of_le
      (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 91)) (Nat.le_refl _))) hm'))
      (Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans al (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 91))) hm'))
      (Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_trans bl (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 91))) hm'))]
    exact zB m hm
  · rw [fr2 i hi ir ia ib]
    cases hi with
    | inl h => exact keep i h
    | inr h => exact fr1 i hiB (fun j hj => Found.Pnp1592.gb R i j hj
        (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble 18 92 = true)) R) h))

end Found.Pnp1593

#print axioms Found.Pnp1593.low13
#print axioms Found.Pnp1593.rec_stepCo

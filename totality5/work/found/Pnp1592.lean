/-
  T330 piece 1592. found/Pnp1592 -- the pre-check keeps the loop state (route (a)-2, PNP_MAP note 91
  progress 230). In the record loop (Pnp1430, Pnp1431) the state between registers is Ready R W m s jv x P:
  the record window R .. R + 91 with the field block at R + 13 (field width W, pointer R + 16 at P), the
  supply onesL s at R + 24 + 12, the width onesL W at R + 24 + 5 and the node jv at R + 24 + 6. co_ready:
  the pre-check co_run (Pnp1591) with G = R + 13, sources R + 24 + 12, R + 24 + 5, R + 24 + 6 and its block
  B .. B + 25 above the record window ends at bsel coB E Nn, and when coB holds the state is Ready again
  with the same P, the block is empty and every register outside the block is kept or (in the field
  block) restored.

  ga, gb, co_ready.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1591
import found.Pnp1430

namespace Found.Pnp1592

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1339 (fldA)
open Found.Pnp1585 (CoPreAt)
open Found.Pnp1586 (CntChk2At)
open Found.Pnp1587 (CoLoadAt)
open Found.Pnp1583 (OffChkAt)
open Found.Pnp1588 (coB)
open Found.Pnp1590 (CoEndAt)
open Found.Pnp1430 (Ready)

/-- A record register below the field block differs from it. -/
theorem ga (R c j : Nat) (hc : c < 13) : Nat.beq (R + c) (R + 13 + j) = false :=
  Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) (Nat.le_add_right (R + 13) j))

/-- A register above the field block differs from it. -/
theorem gb (R X j : Nat) (hj : j <= 4) (hX : R + 18 <= X) : Nat.beq X (R + 13 + j) = false :=
  Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) (R + 13)) hX)

theorem le24 (R c : Nat) : R + 18 <= R + 24 + c :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble 18 24 = true)) R) (Nat.le_add_right _ c)

theorem co_ready (xs : List (List Bool)) (q : List IIns) (o k R B Nn : Nat)
    (b1 b2 b3 e1 c1 c2 e2 : Nat)
    (a1 f1 a2 f2 a3 f3 Y Y2 E3 : Nat) (ps0 ps1 ps2 : List Bool)
    (d1 d2 d3 o4 e5 E4 : Nat) (h1 g1 h2 g2 h3 u1 u2 u3 mm : Nat) (qa0 qa1 qa2 : List Bool)
    (r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 : Nat) (h1' g1' h2' g2' h3' u1' u2' u3' mm' : Nat) (psC qb0 qb2 : List Bool)
    (he1 : CoPreAt q o k (R + 13) (B + 8) (B + 9) B b1 b2 b3 e1)
    (he2 : CoLoadAt q e1 (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) (B + 10) (B + 9) c1 c2 e2)
    (he3 : CntChk2At q e2 k (B + 10) a1 f1 a2 f2 a3 f3 (B + 1) Y Y2 E3 Nn ps0 ps1 ps2)
    (he4 : OffChkAt q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6) (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn
      h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm'
      psC qb0 qa1 qb2)
    (he5 : CoEndAt q E4 B) (hRB : R + 92 <= B)
    (W m s P : Nat) (jv : List Bool) (x : Nat -> List Bool) (rd : Ready R W m s jv x P)
    (hB : forall i, B <= i -> i < B + 26 -> x i = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (coB xs k s W ps0 qa1 (fldA xs k P W 0) (fldA xs k P W 1) jv
        (rdL xs k (binV (rA psC jv)) W [])) (E4 + 26) Nn) y /\
      (coB xs k s W ps0 qa1 (fldA xs k P W 0) (fldA xs k P W 1) jv (rdL xs k (binV (rA psC jv)) W []) = true ->
        Ready R W m s jv y P /\ (forall m, m < 26 -> y (B + m) = []) /\
        (forall j, j <= 4 -> y (R + 13 + j) = x (R + 13 + j)) /\
        forall i, (i < B \/ B + 26 <= i) -> (forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false) -> y i = x i) := by
  have lt92 : forall X, X < R + 92 -> X < B \/ B + 26 <= X := fun X h => Or.inl (Nat.lt_of_lt_of_le h hRB)
  have w24 : forall c, Nat.ble (c + 1) 68 = true -> R + 24 + c < R + 92 := fun c hc =>
    Nat.add_lt_add_left (Nat.le_of_ble_eq_true hc) (R + 24)
  have hGB : R + 13 + 5 <= B \/ B + 26 <= R + 13 :=
    Or.inl (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble 18 92 = true)) R) hRB)
  have nb := Found.Pnp1325.nb
  obtain ⟨N, y, Rr, fin⟩ := Found.Pnp1591.co_run xs q o k (R + 13) B (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) Nn
    b1 b2 b3 e1 c1 c2 e2 a1 f1 a2 f2 a3 f3 Y Y2 E3 ps0 ps1 ps2 d1 d2 d3 o4 e5 E4 h1 g1 h2 g2 h3 u1 u2 u3 mm
    qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm' psC qb0 qb2 he1 he2 he3 he4 he5 hGB
    (lt92 _ (w24 12 rfl)) (lt92 _ (w24 5 rfl)) (lt92 _ (w24 6 rfl))
    (nb (R + 24) 5 12 rfl) (nb (R + 24) 6 12 rfl) (nb (R + 24) 6 5 rfl)
    (fun j hj => gb R _ j hj (le24 R 12)) (fun j hj => gb R _ j hj (le24 R 5)) (fun j hj => gb R _ j hj (le24 R 6))
    s W W (x (R + 16)) jv x rd.w13 rd.z14 rd.z15 rfl rd.z17 rd.v12 rd.v5 rd.v6 hB
  rw [rd.pos] at Rr fin
  refine ⟨N, y, Rr, fun hc => ?_⟩
  obtain ⟨zB, gG, fr⟩ := fin hc
  -- every register of the record window
  have kp : forall X, X < R + 92 -> (forall j, j <= 4 -> Nat.beq X (R + 13 + j) = false) -> y X = x X :=
    fun X hX hg => fr X (lt92 X hX) hg
  have lowk : forall c, c < 13 -> y (R + c) = x (R + c) := fun c hc =>
    kp _ (Nat.add_lt_add_left (Nat.lt_trans hc (Nat.le_of_ble_eq_true (rfl : Nat.ble 14 92 = true))) R)
      (fun j _ => ga R c j hc)
  have hik : forall X, R + 18 <= X -> X < R + 92 -> y X = x X := fun X h1 h2 => kp X h2 (fun j hj => gb R X j hj h1)
  have hik24 : forall c, Nat.ble (c + 1) 68 = true -> y (R + 24 + c) = x (R + 24 + c) := fun c hc =>
    hik _ (le24 R c) (w24 c hc)
  have hR18 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> y (R + c) = x (R + c) := fun c h1 h2 =>
    hik _ (Nat.add_le_add_left (Nat.le_of_ble_eq_true h1) R) (Nat.add_lt_add_left (Nat.le_of_ble_eq_true h2) R)
  have lt68 : forall c, Nat.ble (c + 1) 63 = true -> Nat.ble (c + 1) 68 = true := fun c h =>
    Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h) (Nat.le_of_ble_eq_true (rfl : Nat.ble 63 68 = true)))
  have lt68' : forall c, Nat.ble (c + 1) 16 = true -> Nat.ble (c + 1) 68 = true := fun c h =>
    Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h) (Nat.le_of_ble_eq_true (rfl : Nat.ble 16 68 = true)))
  refine ⟨⟨fun j hj => (lowk j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true (rfl : Nat.ble 12 13 = true)))).trans (rd.z j hj),
    (lowk 12 (Nat.lt_succ_self 12)).trans rd.m12, (gG 0 (Nat.zero_le 4)).trans rd.w13,
    (gG 1 (Nat.le_of_ble_eq_true rfl)).trans rd.z14, (gG 2 (Nat.le_of_ble_eq_true rfl)).trans rd.z15,
    by rw [show y (R + 16) = x (R + 16) from gG 3 (Nat.le_of_ble_eq_true rfl)]; exact rd.pos,
    (gG 4 (Nat.le_refl 4)).trans rd.z17,
    (hR18 18 rfl rfl).trans rd.w18, (hR18 19 rfl rfl).trans rd.z19, (hR18 20 rfl rfl).trans rd.z20,
    (hR18 21 rfl rfl).trans rd.z21, (hR18 22 rfl rfl).trans rd.z22, (hR18 23 rfl rfl).trans rd.j23,
    (hik24 5 rfl).trans rd.v5, (hik24 6 rfl).trans rd.v6, (hik24 12 rfl).trans rd.v12,
    fun c a b d e f => (hik24 c (lt68' c b)).trans (rd.lo c a b d e f),
    fun c a b => (hik24 c (lt68 c b)).trans (rd.mid c a b),
    (hik24 63 rfl).trans rd.g63, (hik24 64 rfl).trans rd.g64, (hik24 65 rfl).trans rd.g65,
    (hik24 66 rfl).trans rd.g66, (hik24 67 rfl).trans rd.g67⟩, zB, gG, fr⟩

end Found.Pnp1592

#print axioms Found.Pnp1592.ga
#print axioms Found.Pnp1592.gb
#print axioms Found.Pnp1592.co_ready
#print axioms Found.Pnp1592.le24

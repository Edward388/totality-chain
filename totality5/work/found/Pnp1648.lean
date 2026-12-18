/-
  T330 piece 1648. found/Pnp1648 -- the cover pass as a decision (route (a)-2, PNP_MAP note 91
  progress 290, completeness step D9f): cov_passD is cov_passF (Pnp1618) with cov_loopD (Pnp1647), so
  its reject branch also says why: for the cover list pointer qs (with binV qs = Q0 + W) some entry
  i of the item list has the reject reason CWhy (Pnp1646).

  cov_passD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1618
import found.Pnp1463
import found.Pnp1647


namespace Found.Pnp1648

set_option autoImplicit false

open Found.Pnp1463 (CovPreAt)

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1323 (BUAt bu_run Dist4)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1430 (fN)
open Found.Pnp1440 (cp1)
open Found.Pnp1454 (ent MSt ASt)
open Found.Pnp1455 (CSt)
open Found.Pnp1457 (R6St)
open Found.Pnp1462 (ItemOK CovLoopAt cov_loop)

theorem cov_passD (xs : List (List Bool)) (q : List IIns) (o k Rc R4 R5 R6 WS RS WC QB PJs nJs Qs Cnt Ex Nn a1 a2 nx : Nat)
    (b : Nat -> Nat) (D : Nat -> Nat) (ps : Nat -> List Bool) (L : Nat -> Nat -> Nat) (m : Nat) (A : Nat -> Nat)
    (hp : CovPreAt q o k Rc R4 R5 R6 WS RS WC QB Qs Cnt b)
    (he : CovLoopAt q (b 11) k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn a1 a2 nx D ps L m A)
    (h4 : Rc + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (hWS : WS < Rc) (hRS : RS < Rc) (hWC : WC < Rc) (hQB : QB < Rc)
    (hPJ : PJs < Rc) (hnJ : nJs < Rc) (hQ : Qs < Rc) (hC : Cnt < Rc)
    (dQC : Nat.beq Qs Cnt = false) (dQW : Nat.beq Qs WS = false) (dQR : Nat.beq Qs RS = false)
    (dQV : Nat.beq Qs WC = false) (dQP : Nat.beq Qs PJs = false)
    (dQn : Nat.beq Qs nJs = false) (dCW : Nat.beq Cnt WS = false) (dCR : Nat.beq Cnt RS = false)
    (dCV : Nat.beq Cnt WC = false) (dCP : Nat.beq Cnt PJs = false)
    (dCn : Nat.beq Cnt nJs = false)
    (W rI Wc nJ Q0 : Nat) (pj qb : List Bool) (x : Nat -> List Bool)
    (zc : forall c, c < 92 -> x (Rc + c) = []) (z4 : forall c, c < 92 -> x (R4 + c) = [])
    (z5 : forall c, c < 92 -> x (R5 + c) = []) (z6 : forall c, c < 92 -> x (R6 + c) = [])
    (xW : x WS = onesL W) (xR : x RS = onesL rI) (xV : x WC = onesL Wc) (xB : x QB = qb) (hqb : binV qb = Q0)
    (xPJ : x PJs = pj) (xnJ : x nJs = onesL nJ) (xQ : x Qs = []) (xC : x Cnt = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Ex y /\ (Exists fun qs => binV qs = Q0 + 1 * W /\
        forall i, i < binV (fN xs k Q0 W 0) ->
          ItemOK xs k W rI Wc nJ (binV (fN xs k Q0 W 0)) m pj qs ps (ent xs k (Q0 + 1 * W) W rI i)) /\
        (forall z, z < Rc -> Nat.beq z Cnt = false -> Nat.beq z Qs = false -> y z = x z) /\
        (forall z, R6 + 92 <= z -> y z = x z)) \/
      (IRuns xs q N o x Nn y /\ Exists fun qs => binV qs = Q0 + 1 * W /\
        Exists fun i => i < binV (fN xs k Q0 W 0) /\
          Found.Pnp1646.CWhy xs k W rI Wc nJ (binV (fN xs k Q0 W 0)) m pj qs ps (ent xs k (Q0 + 1 * W) W rI i)) := by
  have Lt : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun _ h => Nat.le_of_ble_eq_true h
  have l4 : Rc + 92 <= R4 + 0 := h4
  have l5 : Rc + 92 <= R5 := Nat.le_trans h4 (Nat.le_trans (Nat.le_add_right R4 92) h5)
  have l6 : Rc + 92 <= R6 := Nat.le_trans l5 (Nat.le_trans (Nat.le_add_right R5 92) h6)
  have l45 : R4 + 92 <= R6 := Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6)
  -- disjointness of an area register from a register below or above
  have lo : forall z B, z < B -> forall c, Nat.beq z (B + c) = false := fun z B h c =>
    nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right B c))
  have hi : forall z B c, c < 92 -> B + 92 <= z -> Nat.beq z (B + c) = false := fun z B c hc h =>
    nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc B) h)
  have hiR : forall B c B2 d, c < 92 -> B + 92 <= B2 -> Nat.beq (B2 + d) (B + c) = false := fun B c B2 d hc h =>
    hi _ B c hc (Nat.le_trans h (Nat.le_add_right B2 d))
  have loR : forall B c B2 d, c < 92 -> B + 92 <= B2 -> Nat.beq (B + c) (B2 + d) = false := fun B c B2 d hc h =>
    hcd' _ _ (hiR B c B2 d hc h)
  have Rc0 : Rc <= Rc + 0 := Nat.le_refl Rc
  have lw : forall z, z < Rc -> forall B, Rc <= B -> forall c, Nat.beq z (B + c) = false := fun z hz B hB c =>
    lo z B (Nat.lt_of_lt_of_le hz hB) c
  have lw' : forall z, z < Rc -> forall B, Rc <= B -> forall c, Nat.beq (B + c) z = false := fun z hz B hB c =>
    hcd' _ _ (lw z hz B hB c)
  have r4 : Rc <= R4 := Nat.le_trans (Nat.le_add_right Rc 92) h4
  have r5 : Rc <= R5 := Nat.le_trans (Nat.le_add_right Rc 92) l5
  have r6 : Rc <= R6 := Nat.le_trans (Nat.le_add_right Rc 92) l6
  -- 1-3: copies into the scan area
  obtain ⟨N1, y1, R1, b1, k1⟩ := cp1 xs q o WS (Rc + 13) (Rc + 14) (b 1) hp.c1 (lw _ hWS Rc Rc0 14) (nb Rc 13 14 rfl)
    (lw _ hWS Rc Rc0 13) (onesL W) x xW (zc 13 (Lt 13 rfl)) (zc 14 (Lt 14 rfl))
  obtain ⟨N2, y2, R2, b2, k2⟩ := cp1 xs q (b 1) QB (Rc + 16) (Rc + 14) (b 2) hp.c2 (lw _ hQB Rc Rc0 14) (nb Rc 16 14 rfl)
    (lw _ hQB Rc Rc0 16) qb y1 ((k1 _ (lw _ hQB Rc Rc0 13)).trans xB) ((k1 _ (nb Rc 16 13 rfl)).trans (zc 16 (Lt 16 rfl)))
    ((k1 _ (nb Rc 14 13 rfl)).trans (zc 14 (Lt 14 rfl)))
  obtain ⟨N3, y3, R3, b3, k3⟩ := cp1 xs q (b 2) RS (Rc + 25) (Rc + 14) (b 3) hp.c3 (lw _ hRS Rc Rc0 14) (nb Rc 25 14 rfl)
    (lw _ hRS Rc Rc0 25) (onesL rI) y2 ((k2 _ (lw _ hRS Rc Rc0 16)).trans ((k1 _ (lw _ hRS Rc Rc0 13)).trans xR))
    ((k2 _ (nb Rc 25 16 rfl)).trans ((k1 _ (nb Rc 25 13 rfl)).trans (zc 25 (Lt 25 rfl))))
    ((k2 _ (nb Rc 14 16 rfl)).trans ((k1 _ (nb Rc 14 13 rfl)).trans (zc 14 (Lt 14 rfl))))
  have K3 : forall i, Nat.beq i (Rc + 13) = false -> Nat.beq i (Rc + 16) = false -> Nat.beq i (Rc + 25) = false ->
      y3 i = x i := fun i a c d => by rw [k3 i d, k2 i c, k1 i a]
  have K3c : forall c, Nat.beq c 13 = false -> Nat.beq c 16 = false -> Nat.beq c 25 = false -> c < 92 -> y3 (Rc + c) = [] :=
    fun c a d e f => (K3 _ (nb Rc c 13 a) (nb Rc c 16 d) (nb Rc c 25 e)).trans (zc c f)
  have K3o : forall z, (z < Rc \/ Rc + 92 <= z) -> y3 z = x z := fun z hz => by
    cases hz with
    | inl h => exact K3 z (lw _ h Rc Rc0 13) (lw _ h Rc Rc0 16) (lw _ h Rc Rc0 25)
    | inr h => exact K3 z (hi z Rc 13 (Lt 13 rfl) h) (hi z Rc 16 (Lt 16 rfl) h) (hi z Rc 25 (Lt 25 rfl) h)
  have p3 : y3 (Rc + 13 + 3) = qb := by show y3 (Rc + 16) = qb; rw [k3 _ (nb Rc 16 25 rfl)]; exact b2
  -- 4: read the count field
  obtain ⟨N4, y4, _, R4r, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q (b 3) k (Rc + 13) (fun _ => Rc + 19) W 1 hp.fl
    (fun i j _ hj => by
      show Nat.beq (Rc + 19) (Rc + 13 + j) = false
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 19)) Rc))
    (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
    qb y3 (by show y3 (Rc + 13) = onesL W; rw [k3 _ (nb Rc 13 25 rfl), k2 _ (nb Rc 13 16 rfl)]; exact b1)
    (K3c 14 rfl rfl rfl (Lt 14 rfl)) (K3c 15 rfl rfl rfl (Lt 15 rfl)) p3 (K3c 17 rfl rfl rfl (Lt 17 rfl))
  have g4 : forall z, (forall j, j <= 4 -> Nat.beq z (Rc + 13 + j) = false) -> Nat.beq z (Rc + 19) = false -> y4 z = y3 z :=
    fun z a c => fk z a (fun _ _ => c)
  have gA : forall z, (z < Rc \/ Rc + 92 <= z) -> forall j, j <= 4 -> Nat.beq z (Rc + 13 + j) = false := fun z hz j hj => by
    rw [Nat.add_assoc]
    cases hz with
    | inl h => exact lw _ h Rc Rc0 (13 + j)
    | inr h => exact hi z Rc (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)) h
  have gB : forall c, 17 < c -> c < 92 -> forall j, j <= 4 -> Nat.beq (Rc + c) (Rc + 13 + j) = false := fun c h1 _ j hj => by
    rw [Nat.add_assoc]
    exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) h1) Rc)
  have e19 : y4 (Rc + 19) = fN xs k Q0 W 0 := by
    have t := fd 0 (Nat.le_refl 1)
    rw [hqb, K3c 19 rfl rfl rfl (Lt 19 rfl)] at t
    rw [t]; show rdL xs k (Q0 + 0 * W) W [] = rdL xs k (Q0 + 0 * W) W []; rfl
  have K4o : forall z, (z < Rc \/ Rc + 92 <= z) -> y4 z = x z := fun z hz => by
    have c19 : Nat.beq z (Rc + 19) = false := by
      cases hz with
      | inl h => exact lw _ h Rc Rc0 19
      | inr h => exact hi z Rc 19 (Lt 19 rfl) h
    rw [g4 z (gA z hz) c19]; exact K3o z hz
  have K4 : forall c, 17 < c -> c < 92 -> Nat.beq c 19 = false -> y4 (Rc + c) = y3 (Rc + c) := fun c h1 h2 h3 =>
    g4 _ (gB c h1 h2) (nb Rc c 19 h3)
  have l18 : forall c, Nat.ble 18 c = true -> 17 < c := fun _ h => Nat.le_of_ble_eq_true h
  -- 5: the count into unary
  obtain ⟨N5, y5, _, R5r, u19, u20, u28, u21, k5⟩ := bu_run xs q (b 3 + 25 * 1) (Rc + 19) (Rc + 20) (Rc + 28) (Rc + 21) (b 5)
    hp.bu ⟨nb Rc 19 20 rfl, nb Rc 19 28 rfl, nb Rc 19 21 rfl, nb Rc 20 28 rfl, nb Rc 20 21 rfl, nb Rc 28 21 rfl⟩
    (fN xs k Q0 W 0) y4 e19 ((K4 20 (l18 20 rfl) (Lt 20 rfl) rfl).trans (K3c 20 rfl rfl rfl (Lt 20 rfl)))
    ((K4 28 (l18 28 rfl) (Lt 28 rfl) rfl).trans (K3c 28 rfl rfl rfl (Lt 28 rfl)))
    ((K4 21 (l18 21 rfl) (Lt 21 rfl) rfl).trans (K3c 21 rfl rfl rfl (Lt 21 rfl)))
  have K5 : forall z, Nat.beq z (Rc + 19) = false -> Nat.beq z (Rc + 20) = false -> Nat.beq z (Rc + 28) = false ->
      Nat.beq z (Rc + 21) = false -> y5 z = y4 z := k5
  have K5o : forall z, (z < Rc \/ Rc + 92 <= z) -> y5 z = x z := fun z hz => by
    have f : forall c, c < 92 -> Nat.beq z (Rc + c) = false := fun c hc => by
      cases hz with
      | inl h => exact lw _ h Rc Rc0 c
      | inr h => exact hi z Rc c hc h
    rw [K5 z (f 19 (Lt 19 rfl)) (f 20 (Lt 20 rfl)) (f 28 (Lt 28 rfl)) (f 21 (Lt 21 rfl))]; exact K4o z hz
  -- 6-7: the count and the position out of the area
  obtain ⟨N6, y6, R6r, b6, k6⟩ := cp1 xs q (b 5) (Rc + 28) Cnt (Rc + 21) (b 6) hp.c6 (nb Rc 28 21 rfl) (lw _ hC Rc Rc0 21)
    (lw' _ hC Rc Rc0 28) (onesL (binV (fN xs k Q0 W 0))) y5 u28 ((K5o _ (Or.inl hC)).trans xC) u21
  have p5 : y5 (Rc + 16) = y4 (Rc + 13 + 3) := K5 _ (nb Rc 16 19 rfl) (nb Rc 16 20 rfl) (nb Rc 16 28 rfl) (nb Rc 16 21 rfl)
  obtain ⟨N7, y7, R7r, b7, k7⟩ := cp1 xs q (b 6) (Rc + 16) Qs (Rc + 21) (b 7) hp.c7 (nb Rc 16 21 rfl) (lw _ hQ Rc Rc0 21)
    (lw' _ hQ Rc Rc0 16) (y4 (Rc + 13 + 3)) y6 ((k6 _ (lw' _ hC Rc Rc0 16)).trans p5)
    ((k6 _ dQC).trans ((K5o _ (Or.inl hQ)).trans xQ)) ((k6 _ (lw' _ hC Rc Rc0 21)).trans u21)
  have K7 : forall z, Nat.beq z Cnt = false -> Nat.beq z Qs = false -> y7 z = y5 z := fun z a c => by rw [k7 z c, k6 z a]
  -- 8-11: copies into the other three areas
  have aw : forall B, Rc + 92 <= B -> forall c, y7 (B + c) = x (B + c) := fun B hB c => by
    rw [K7 _ (lw' _ hC B (Nat.le_trans (Nat.le_add_right Rc 92) hB) c) (lw' _ hQ B (Nat.le_trans (Nat.le_add_right Rc 92) hB) c)]
    exact K5o _ (Or.inr (Nat.le_trans hB (Nat.le_add_right B c)))
  have bw : forall z, z < Rc -> Nat.beq z Cnt = false -> Nat.beq z Qs = false -> y7 z = x z := fun z hz a c => by
    rw [K7 z a c]; exact K5o z (Or.inl hz)
  obtain ⟨N8, y8, R8r, b8, k8⟩ := cp1 xs q (b 7) WS (R4 + 13) (R4 + 14) (b 8) hp.c8 (lw _ hWS R4 r4 14) (nb R4 13 14 rfl)
    (lw _ hWS R4 r4 13) (onesL W) y7 ((bw _ hWS (hcd' _ _ dCW) (hcd' _ _ dQW)).trans xW)
    ((aw R4 h4 13).trans (z4 13 (Lt 13 rfl))) ((aw R4 h4 14).trans (z4 14 (Lt 14 rfl)))
  obtain ⟨N9, y9, R9r, b9, k9⟩ := cp1 xs q (b 8) WS (R5 + 13) (R5 + 14) (b 9) hp.c9 (lw _ hWS R5 r5 14) (nb R5 13 14 rfl)
    (lw _ hWS R5 r5 13) (onesL W) y8 ((k8 _ (lw _ hWS R4 r4 13)).trans ((bw _ hWS (hcd' _ _ dCW) (hcd' _ _ dQW)).trans xW))
    ((k8 _ (hiR R4 13 R5 13 (Lt 13 rfl) h5)).trans ((aw R5 l5 13).trans (z5 13 (Lt 13 rfl))))
    ((k8 _ (hiR R4 13 R5 14 (Lt 13 rfl) h5)).trans ((aw R5 l5 14).trans (z5 14 (Lt 14 rfl))))
  obtain ⟨N10, y10, R10r, b10, k10⟩ := cp1 xs q (b 9) RS (R5 + 25) (R5 + 14) (b 10) hp.c10 (lw _ hRS R5 r5 14) (nb R5 25 14 rfl)
    (lw _ hRS R5 r5 25) (onesL rI) y9
    ((k9 _ (lw _ hRS R5 r5 13)).trans ((k8 _ (lw _ hRS R4 r4 13)).trans ((bw _ hRS (hcd' _ _ dCR) (hcd' _ _ dQR)).trans xR)))
    ((k9 _ (nb R5 25 13 rfl)).trans ((k8 _ (hiR R4 13 R5 25 (Lt 13 rfl) h5)).trans ((aw R5 l5 25).trans (z5 25 (Lt 25 rfl)))))
    ((k9 _ (nb R5 14 13 rfl)).trans ((k8 _ (hiR R4 13 R5 14 (Lt 13 rfl) h5)).trans ((aw R5 l5 14).trans (z5 14 (Lt 14 rfl)))))
  obtain ⟨N11, y11, R11r, b11, k11⟩ := cp1 xs q (b 10) WC (R6 + 8) (R6 + 7) (b 11) hp.c11 (lw _ hWC R6 r6 7) (nb R6 8 7 rfl)
    (lw _ hWC R6 r6 8) (onesL Wc) y10
    ((k10 _ (lw _ hWC R5 r5 25)).trans ((k9 _ (lw _ hWC R5 r5 13)).trans ((k8 _ (lw _ hWC R4 r4 13)).trans
      ((bw _ hWC (hcd' _ _ dCV) (hcd' _ _ dQV)).trans xV))))
    ((k10 _ (hiR R5 25 R6 8 (Lt 25 rfl) h6)).trans ((k9 _ (hiR R5 13 R6 8 (Lt 13 rfl) h6)).trans
      ((k8 _ (hiR R4 13 R6 8 (Lt 13 rfl) l45)).trans ((aw R6 l6 8).trans (z6 8 (Lt 8 rfl))))))
    ((k10 _ (hiR R5 25 R6 7 (Lt 25 rfl) h6)).trans ((k9 _ (hiR R5 13 R6 7 (Lt 13 rfl) h6)).trans
      ((k8 _ (hiR R4 13 R6 7 (Lt 13 rfl) l45)).trans ((aw R6 l6 7).trans (z6 7 (Lt 7 rfl))))))
  have K11 : forall z, Nat.beq z (R4 + 13) = false -> Nat.beq z (R5 + 13) = false -> Nat.beq z (R5 + 25) = false ->
      Nat.beq z (R6 + 8) = false -> y11 z = y7 z := fun z a c d e => by rw [k11 z e, k10 z d, k9 z c, k8 z a]
  -- the scan area: unchanged by 8-11
  have KS : forall c, c < 92 -> y11 (Rc + c) = y7 (Rc + c) := fun c hc =>
    K11 _ (loR Rc c R4 13 hc h4) (loR Rc c R5 13 hc l5) (loR Rc c R5 25 hc l5) (loR Rc c R6 8 hc l6)
  have KSc : forall c, c < 92 -> y11 (Rc + c) = y5 (Rc + c) := fun c hc =>
    (KS c hc).trans (K7 _ (lw' _ hC Rc Rc0 c) (lw' _ hQ Rc Rc0 c))
  have y5c : forall c, 17 < c -> c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 28 = false ->
      Nat.beq c 21 = false -> y5 (Rc + c) = y3 (Rc + c) := fun c h1 h2 a d e f =>
    (K5 _ (nb Rc c 19 a) (nb Rc c 20 d) (nb Rc c 28 e) (nb Rc c 21 f)).trans (K4 c h1 h2 a)
  have y5g : forall j, j <= 4 -> y5 (Rc + 13 + j) = y4 (Rc + 13 + j) := fun j hj => by
    have a : forall c, Nat.ble 18 c = true -> Nat.beq (Rc + 13 + j) (Rc + c) = false := fun c h => by
      rw [Nat.add_assoc]; exact nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13)
        (Nat.le_of_ble_eq_true h)) Rc)
    exact K5 _ (a 19 rfl) (a 20 rfl) (a 28 rfl) (a 21 rfl)
  have st : MSt Rc W rI y11 (Q0 + 1 * W) (binV (fN xs k Q0 W 0)) :=
    ⟨(KSc 13 (Lt 13 rfl)).trans ((y5g 0 (Nat.zero_le 4)).trans f0),
     (KSc 14 (Lt 14 rfl)).trans ((y5g 1 (Nat.le_of_ble_eq_true rfl)).trans f1),
     (KSc 15 (Lt 15 rfl)).trans ((y5g 2 (Nat.le_of_ble_eq_true rfl)).trans f2),
     by rw [KSc 16 (Lt 16 rfl), p5, f3, hqb],
     (KSc 17 (Lt 17 rfl)).trans ((y5g 4 (Nat.le_refl 4)).trans f4),
     (KSc 19 (Lt 19 rfl)).trans u19, (KSc 20 (Lt 20 rfl)).trans u20, (KSc 21 (Lt 21 rfl)).trans u21,
     (KSc 24 (Lt 24 rfl)).trans ((y5c 24 (l18 24 rfl) (Lt 24 rfl) rfl rfl rfl rfl).trans (K3c 24 rfl rfl rfl (Lt 24 rfl))),
     (KSc 25 (Lt 25 rfl)).trans ((y5c 25 (l18 25 rfl) (Lt 25 rfl) rfl rfl rfl rfl).trans b3),
     (KSc 26 (Lt 26 rfl)).trans ((y5c 26 (l18 26 rfl) (Lt 26 rfl) rfl rfl rfl rfl).trans (K3c 26 rfl rfl rfl (Lt 26 rfl))),
     (KSc 27 (Lt 27 rfl)).trans ((y5c 27 (l18 27 rfl) (Lt 27 rfl) rfl rfl rfl rfl).trans (K3c 27 rfl rfl rfl (Lt 27 rfl))),
     (KSc 28 (Lt 28 rfl)).trans u28⟩
  -- the other areas
  have a4v : forall c, c < 92 -> Nat.beq c 13 = false -> y11 (R4 + c) = [] := fun c hc a => by
    rw [k11 _ (loR R4 c R6 8 hc l45), k10 _ (loR R4 c R5 25 hc h5), k9 _ (loR R4 c R5 13 hc h5), k8 _ (nb R4 c 13 a),
      aw R4 h4 c]; exact z4 c hc
  have a4w : y11 (R4 + 13) = onesL W := by
    rw [k11 _ (loR R4 13 R6 8 (Lt 13 rfl) l45), k10 _ (loR R4 13 R5 25 (Lt 13 rfl) h5), k9 _ (loR R4 13 R5 13 (Lt 13 rfl) h5)]
    exact b8
  have c4 : CSt R4 W 0 y11 :=
    ⟨⟨a4w, a4v 14 (Lt 14 rfl) rfl, a4v 15 (Lt 15 rfl) rfl, a4v 17 (Lt 17 rfl) rfl, a4v 19 (Lt 19 rfl) rfl,
      a4v 20 (Lt 20 rfl) rfl, a4v 21 (Lt 21 rfl) rfl, a4v 24 (Lt 24 rfl) rfl, a4v 25 (Lt 25 rfl) rfl, a4v 26 (Lt 26 rfl) rfl,
      a4v 27 (Lt 27 rfl) rfl⟩, a4v 16 (Lt 16 rfl) rfl, a4v 23 (Lt 23 rfl) rfl, a4v 28 (Lt 28 rfl) rfl⟩
  have a5v : forall c, c < 92 -> Nat.beq c 13 = false -> Nat.beq c 25 = false -> y11 (R5 + c) = [] := fun c hc a d => by
    rw [k11 _ (loR R5 c R6 8 hc h6), k10 _ (nb R5 c 25 d), k9 _ (nb R5 c 13 a), k8 _ (hiR R4 13 R5 c (Lt 13 rfl) h5),
      aw R5 l5 c]; exact z5 c hc
  have c5 : CSt R5 W rI y11 :=
    ⟨⟨by rw [k11 _ (loR R5 13 R6 8 (Lt 13 rfl) h6), k10 _ (nb R5 13 25 rfl)]; exact b9,
      a5v 14 (Lt 14 rfl) rfl rfl, a5v 15 (Lt 15 rfl) rfl rfl, a5v 17 (Lt 17 rfl) rfl rfl, a5v 19 (Lt 19 rfl) rfl rfl,
      a5v 20 (Lt 20 rfl) rfl rfl, a5v 21 (Lt 21 rfl) rfl rfl, a5v 24 (Lt 24 rfl) rfl rfl,
      by rw [k11 _ (loR R5 25 R6 8 (Lt 25 rfl) h6)]; exact b10,
      a5v 26 (Lt 26 rfl) rfl rfl, a5v 27 (Lt 27 rfl) rfl rfl⟩,
      a5v 16 (Lt 16 rfl) rfl rfl, a5v 23 (Lt 23 rfl) rfl rfl, a5v 28 (Lt 28 rfl) rfl rfl⟩
  have a6v : forall c, c < 92 -> Nat.beq c 8 = false -> y11 (R6 + c) = [] := fun c hc a => by
    rw [k11 _ (nb R6 c 8 a), k10 _ (hiR R5 25 R6 c (Lt 25 rfl) h6), k9 _ (hiR R5 13 R6 c (Lt 13 rfl) h6),
      k8 _ (hiR R4 13 R6 c (Lt 13 rfl) l45), aw R6 l6 c]; exact z6 c hc
  have c6 : R6St R6 Wc y11 :=
    ⟨a6v 1 (Lt 1 rfl) rfl, a6v 2 (Lt 2 rfl) rfl, a6v 3 (Lt 3 rfl) rfl, a6v 4 (Lt 4 rfl) rfl, a6v 5 (Lt 5 rfl) rfl,
      a6v 6 (Lt 6 rfl) rfl, a6v 7 (Lt 7 rfl) rfl, b11⟩
  -- the low registers
  have lowK : forall z, z < Rc -> y11 z = y7 z := fun z hz =>
    K11 z (lw _ hz R4 r4 13) (lw _ hz R5 r5 13) (lw _ hz R5 r5 25) (lw _ hz R6 r6 8)
  have yP : y11 PJs = pj := (lowK _ hPJ).trans ((bw _ hPJ (hcd' _ _ dCP) (hcd' _ _ dQP)).trans xPJ)
  have yn : y11 nJs = onesL nJ := (lowK _ hnJ).trans ((bw _ hnJ (hcd' _ _ dCn) (hcd' _ _ dQn)).trans xnJ)
  have yQ : y11 Qs = y4 (Rc + 13 + 3) := (lowK _ hQ).trans b7
  have yC : y11 Cnt = onesL (binV (fN xs k Q0 W 0)) := (lowK _ hC).trans ((k7 _ (hcd' _ _ dQC)).trans b6)
  have R011 := iruns_seq xs q _ N11 _ _ _ _ _ _ (iruns_seq xs q _ N10 _ _ _ _ _ _ (iruns_seq xs q _ N9 _ _ _ _ _ _
    (iruns_seq xs q _ N8 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _ (iruns_seq xs q _ N6 _ _ _ _ _ _
    (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _
    (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4r) R5r) R6r) R7r) R8r) R9r) R10r) R11r
  obtain ⟨N12, y12, r12⟩ := Found.Pnp1647.cov_loopD xs q (b 11) k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn a1 a2 nx D ps L m A he h4 h5 h6
    hPJ hnJ hQ hC W rI rI Wc nJ (binV (fN xs k Q0 W 0)) pj (y4 (Rc + 13 + 3)) (binV (fN xs k Q0 W 0)) (Q0 + 1 * W) y11
    st c4 c5 c6 yP yn yQ yC
  cases r12 with
  | inr F => exact ⟨_, y12, Or.inr ⟨iruns_seq xs q _ N12 _ _ _ _ _ _ R011 F.1, y4 (Rc + 13 + 3), by rw [f3, hqb], F.2⟩⟩
  | inl A12 =>
    obtain ⟨R12, ok, fr⟩ := A12
    refine ⟨_, y12, Or.inl ⟨iruns_seq xs q _ N12 _ _ _ _ _ _ R011 R12, ⟨y4 (Rc + 13 + 3), by rw [f3, hqb], ok⟩,
      fun z hz a c => ?_, fun z hz => ?_⟩⟩
    · rw [fr.2.2.2.2.2 z (Or.inl hz), lowK z hz]
      exact bw z hz a c
    · have hz' : Rc + 92 <= z := Nat.le_trans l6 (Nat.le_trans (Nat.le_add_right R6 92) hz)
      rw [fr.2.2.2.2.2 z (Or.inr hz),
        K11 z (hi z R4 13 (Lt 13 rfl) (Nat.le_trans l45 (Nat.le_trans (Nat.le_add_right R6 92) hz)))
          (hi z R5 13 (Lt 13 rfl) (Nat.le_trans h6 (Nat.le_trans (Nat.le_add_right R6 92) hz)))
          (hi z R5 25 (Lt 25 rfl) (Nat.le_trans h6 (Nat.le_trans (Nat.le_add_right R6 92) hz)))
          (hi z R6 8 (Lt 8 rfl) hz),
        K7 z (nb_gt _ _ (Nat.lt_of_lt_of_le hC (Nat.le_trans (Nat.le_add_right Rc 92) hz')))
          (nb_gt _ _ (Nat.lt_of_lt_of_le hQ (Nat.le_trans (Nat.le_add_right Rc 92) hz')))]
      exact K5o z (Or.inr hz')

end Found.Pnp1648

#print axioms Found.Pnp1648.cov_passD

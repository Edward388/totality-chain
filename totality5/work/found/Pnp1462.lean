/-
  T330 piece 1462. found/Pnp1462 -- the cover loop over the listed items (route (a)-2, PNP_MAP
  note 91 progress 101, (C1)): a scan area at Rc laid out as in Pnp1454 (field group Rc + 13 ..
  Rc + 17 with position Rc + 16, block number Rc + 23, advance registers Rc + 24 .. Rc + 27 with the
  rest in unary in Rc + 25, count in unary in Rc + 28) walks the item list with stride itemL. CovLoopAt:
  pop the count (empty: Ex), empty Rc + 23, read the item's block number onto it, run the item cover
  check ItemCovAt of Pnp1461 (with Rc as its value area), then move the position by rest and go round.
  The items looked up are all the listed items (a fixed count), not only the earlier ones.
  cov_loop: the run reaches Ex and then every listed block passes the item check, or Nn.

  ItemOK, r6_tr, CovLoopAt, cov_loop.
    * ItemOK, CovLoopAt; r6_tr, cov_loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1461

namespace Found.Pnp1462

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp irun1_push)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1290 (AdvAt adv_run)
open Found.Pnp1294 (rA)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1454 (ent MSt ASt e_ent)
open Found.Pnp1455 (CSt)
open Found.Pnp1456 (memL cov1 cst_tr)
open Found.Pnp1457 (R6St)
open Found.Pnp1458 (ast_of)
open Found.Pnp1460 (succL)
open Found.Pnp1461 (ItemCovAt item_cov)

/-- The item check of one block number e. -/
def ItemOK (xs : List (List Bool)) (k W rI Wc nJ cnt m : Nat) (pj qs : List Bool) (ps : Nat -> List Bool)
    (e : List Bool) : Prop :=
  (binV e = 0 \/ succL xs k (binV pj) W 0 nJ e \/ succL xs k (binV qs) W rI cnt e) /\
  forall d, d < m -> cov1 (rdL xs k (binV (rA (ps d) e)) Wc []) (memL xs k (binV pj) W 0 nJ) (memL xs k (binV qs) W rI cnt)

theorem r6_tr (R6 Wc : Nat) (x y : Nat -> List Bool) (h : R6St R6 Wc x) (k : forall c, c < 92 -> y (R6 + c) = x (R6 + c)) :
    R6St R6 Wc y :=
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun _ h => Nat.le_of_ble_eq_true h
  ⟨(k 1 (L 1 rfl)).trans h.g1, (k 2 (L 2 rfl)).trans h.g2, (k 3 (L 3 rfl)).trans h.g3, (k 4 (L 4 rfl)).trans h.g4,
    (k 5 (L 5 rfl)).trans h.z5, (k 6 (L 6 rfl)).trans h.z6, (k 7 (L 7 rfl)).trans h.z7, (k 8 (L 8 rfl)).trans h.s8⟩

structure CovLoopAt (q : List IIns) (o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn a1 a2 nx : Nat) (D : Nat -> Nat)
    (ps : Nat -> List Bool) (L : Nat -> Nat -> Nat) (m : Nat) (A : Nat -> Nat) : Prop where
  hd : inthI q o = some (.base (.pop (Rc + 28) Ex a1 a1))
  cl : ClrAt q a1 (Rc + 23) a2
  fl : FldsAt q a2 k (Rc + 13) (fun _ => Rc + 23) 1
  ic : ItemCovAt q (a2 + 25 * 1) k Rc R4 R5 R6 PJs nJs Qs Cnt Nn D ps L m A
  dm : D m = nx
  pj : inthI q nx = some (.base (.push (Rc + 24) true))
  ad : AdvAt q (nx + 1) (Rc + 24) (Rc + 25) (Rc + 26) (Rc + 16) (Rc + 27)
  bk : inthI q (nx + 1 + 15) = some (.base (.jmp o))

theorem cov_loop (xs : List (List Bool)) (q : List IIns) (o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn a1 a2 nx : Nat)
    (D : Nat -> Nat) (ps : Nat -> List Bool) (L : Nat -> Nat -> Nat) (m : Nat) (A : Nat -> Nat)
    (he : CovLoopAt q o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn a1 a2 nx D ps L m A)
    (h4 : Rc + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (hPJ : PJs < Rc) (hnJ : nJs < Rc) (hQ : Qs < Rc) (hC : Cnt < Rc)
    (W rest rI Wc nJ cnt : Nat) (pj qs : List Bool) :
    forall (n P : Nat) (x : Nat -> List Bool), MSt Rc W rest x P n ->
    CSt R4 W 0 x -> CSt R5 W rI x -> R6St R6 Wc x ->
    x PJs = pj -> x nJs = onesL nJ -> x Qs = qs -> x Cnt = onesL cnt ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Ex y /\ (forall i, i < n -> ItemOK xs k W rI Wc nJ cnt m pj qs ps (ent xs k P W rest i)) /\
        ASt Rc W rest y /\ y (Rc + 28) = [] /\ CSt R4 W 0 y /\ CSt R5 W rI y /\ R6St R6 Wc y /\
        forall i, (i < Rc \/ R6 + 92 <= i) -> y i = x i) \/
      IRuns xs q N o x Nn y
  | 0, P, x, st, s4, s5, s6, _, _, _, _ =>
    ⟨1, x, Or.inl ⟨irun1_pop_nil xs q o (Rc + 28) Ex a1 a1 he.hd x st.cnt, fun i hi => absurd hi (Nat.not_lt_zero i),
      ast_of Rc W rest x P 0 st, st.cnt, s4, s5, s6, fun _ _ => rfl⟩⟩
  | n + 1, P, x, st, s4, s5, s6, xPJ, xnJ, xQ, xC => by
    have Lt : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
    have l46 : R4 <= R6 := Nat.le_trans (Nat.le_add_right R4 92) (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6))
    have oR2 : forall z, (z < Rc \/ Rc + 92 <= z) -> forall c, c < 92 -> Nat.beq z (Rc + c) = false := fun z hz c hc => by
      cases hz with
      | inl v => exact nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right Rc c))
      | inr v => exact nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc Rc) v)
    have up : forall z, R4 <= z -> Rc + 92 <= z := fun z h => Nat.le_trans h4 h
    -- pop the count
    have R0 := irun1_pop_cons xs q o (Rc + 28) Ex a1 a1 he.hd x true (onesL n) st.cnt
    let x0 := upd x (Rc + 28) (onesL n)
    have k0 : forall i, Nat.beq i (Rc + 28) = false -> x0 i = x i := fun i hi => upd_other x _ i _ hi
    obtain ⟨y1, R1, c23, k1⟩ := clr_run xs q a1 (Rc + 23) a2 he.cl (x0 (Rc + 23)) x0 rfl
    have K1 : forall c, Nat.beq c 23 = false -> Nat.beq c 28 = false -> y1 (Rc + c) = x (Rc + c) := fun c a b =>
      (k1 _ (nb Rc c 23 a)).trans (k0 _ (nb Rc c 28 b))
    have p1 : binV (y1 (Rc + 13 + 3)) = P := by show binV (y1 (Rc + 16)) = P; rw [K1 16 rfl rfl]; exact st.g3
    obtain ⟨N2, y2, _, R2, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q a2 k (Rc + 13) (fun _ => Rc + 23) W 1 he.fl
      (fun i j _ hj => by
        show Nat.beq (Rc + 23) (Rc + 13 + j) = false
        rw [Nat.add_assoc]
        exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) Rc))
      (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
      (y1 (Rc + 13 + 3)) y1 ((K1 13 rfl rfl).trans st.g0) ((K1 14 rfl rfl).trans st.g1) ((K1 15 rfl rfl).trans st.g2) rfl
      ((K1 17 rfl rfl).trans st.g4)
    have gR : forall c, (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (Rc + c) (Rc + 13 + j) = false := fun c hc j hj => by
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) hc.1) Rc)
    have l1 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> 17 < c /\ c < 92 := fun c a b =>
      ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
    have K2 : forall c, (17 < c /\ c < 92) -> Nat.beq c 23 = false -> Nat.beq c 28 = false -> y2 (Rc + c) = x (Rc + c) :=
      fun c hc a b => (fk _ (gR c hc) (fun _ _ => nb Rc c 23 a)).trans (K1 c a b)
    have K2o : forall i, (i < Rc \/ Rc + 92 <= i) -> y2 i = x i := fun i hi => by
      rw [fk i (fun j hj => by rw [Nat.add_assoc]; exact oR2 i hi (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
        (fun _ _ => oR2 i hi 23 (Lt 23 rfl)), k1 i (oR2 i hi 23 (Lt 23 rfl))]
      exact k0 i (oR2 i hi 28 (Lt 28 rfl))
    have e23 : y2 (Rc + 23) = ent xs k P W rest 0 := by
      have t := fd 0 (Nat.le_refl 1)
      rw [p1, c23] at t
      rw [t]; show rdL xs k (P + 0 * W) W [] = rdL xs k (P + 0 * (W + rest)) W []
      rw [Nat.zero_mul, Nat.zero_mul]
    have R02 := iruns_seq xs q _ N2 _ _ _ _ _ _ (iruns_seq xs q 1 _ _ _ _ _ _ _ R0 R1) R2
    have hi4 : forall c, c < 92 -> Rc + 92 <= R4 + c := fun c _ => Nat.le_trans h4 (Nat.le_add_right R4 c)
    have hi5 : forall c, c < 92 -> Rc + 92 <= R5 + c := fun c _ =>
      Nat.le_trans (Nat.le_trans h4 (Nat.le_trans (Nat.le_add_right R4 92) h5)) (Nat.le_add_right R5 c)
    have hi6 : forall c, c < 92 -> Rc + 92 <= R6 + c := fun c _ => Nat.le_trans (up R6 l46) (Nat.le_add_right R6 c)
    -- the item cover check
    obtain ⟨N3, y3, r3⟩ := item_cov xs q (a2 + 25 * 1) k Rc R4 R5 R6 PJs nJs Qs Cnt Nn D ps L m A he.ic h4 h5 h6 hPJ hnJ hQ hC
      W rI Wc nJ cnt (ent xs k P W rest 0) pj qs y2
      (cst_tr R4 W 0 x y2 s4 (fun c hc => K2o _ (Or.inr (hi4 c hc))))
      (cst_tr R5 W rI x y2 s5 (fun c hc => K2o _ (Or.inr (hi5 c hc))))
      (r6_tr R6 Wc x y2 s6 (fun c hc => K2o _ (Or.inr (hi6 c hc)))) e23
      ((K2o _ (Or.inl hPJ)).trans xPJ) ((K2o _ (Or.inl hnJ)).trans xnJ) ((K2o _ (Or.inl hQ)).trans xQ)
      ((K2o _ (Or.inl hC)).trans xC)
    cases r3 with
    | inr F => exact ⟨_, y3, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R02 F)⟩
    | inl A3 =>
      obtain ⟨R3, pc, cv, c4, c5, c6, fr3⟩ := A3
      rw [he.dm] at R3
      have Y3 : forall c, c < 92 -> y3 (Rc + c) = y2 (Rc + c) := fun c hc =>
        fr3 _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc Rc) h4))
      have R6r := irun1_push xs q nx (Rc + 24) true he.pj y3
      let y6 := upd y3 (Rc + 24) (true :: y3 (Rc + 24))
      have K6 : forall i, Nat.beq i (Rc + 24) = false -> y6 i = y3 i := fun i h => upd_other y3 _ i _ h
      have z24 : y3 (Rc + 24) = [] := by rw [Y3 24 (Lt 24 rfl), K2 24 (l1 24 rfl rfl) rfl rfl]; exact st.z24
      have y24 : y6 (Rc + 24) = onesL 1 := by
        show upd y3 (Rc + 24) (true :: y3 (Rc + 24)) (Rc + 24) = true :: []; rw [upd_same, z24]
      have Y6 : forall c, c < 92 -> Nat.beq c 24 = false -> y6 (Rc + c) = y2 (Rc + c) := fun c hc f =>
        (K6 _ (nb Rc c 24 f)).trans (Y3 c hc)
      obtain ⟨N7, y7, _, R7, yj, yW, yW2, yp, _, yt, kp⟩ := adv_run xs q (nx + 1) (Rc + 24) (Rc + 25) (Rc + 26) (Rc + 16) (Rc + 27)
        he.ad (nb Rc 16 27 rfl) (nb Rc 26 25 rfl) (nb Rc 16 25 rfl) (nb Rc 27 25 rfl) (nb Rc 24 25 rfl) (nb Rc 16 26 rfl)
        (nb Rc 27 26 rfl) (nb Rc 24 26 rfl) (nb Rc 25 16 rfl) (nb Rc 25 27 rfl) (nb Rc 26 16 rfl) (nb Rc 26 27 rfl)
        (nb Rc 25 26 rfl) (nb Rc 24 16 rfl) (nb Rc 24 27 rfl) (nb Rc 25 24 rfl) (nb Rc 26 24 rfl) (nb Rc 16 24 rfl)
        (nb Rc 27 24 rfl) rest ((y6 (Rc + 16)).length + 1 * rest) 1 y6 (y6 (Rc + 16)) y24
        ((Y6 25 (Lt 25 rfl) rfl).trans ((K2 25 (l1 25 rfl rfl) rfl rfl).trans st.w25))
        ((Y6 26 (Lt 26 rfl) rfl).trans ((K2 26 (l1 26 rfl rfl) rfl rfl).trans st.z26)) rfl
        ((Y6 27 (Lt 27 rfl) rfl).trans ((K2 27 (l1 27 rfl rfl) rfl rfl).trans st.z27)) (Nat.le_refl _)
      have K7 : forall c, Nat.beq c 24 = false -> Nat.beq c 25 = false -> Nat.beq c 26 = false -> Nat.beq c 16 = false ->
          Nat.beq c 27 = false -> y7 (Rc + c) = y6 (Rc + c) := fun c a b d f g =>
        kp _ (nb Rc c 24 a) (nb Rc c 25 b) (nb Rc c 26 d) (nb Rc c 16 f) (nb Rc c 27 g)
      have K7o : forall i, (i < Rc \/ Rc + 92 <= i) -> y7 i = y3 i := fun i hi => by
        rw [kp i (oR2 i hi 24 (Lt 24 rfl)) (oR2 i hi 25 (Lt 25 rfl)) (oR2 i hi 26 (Lt 26 rfl)) (oR2 i hi 16 (Lt 16 rfl))
          (oR2 i hi 27 (Lt 27 rfl))]
        exact K6 i (oR2 i hi 24 (Lt 24 rfl))
      have R8 := irun1_jmp xs q (nx + 1 + 15) o he.bk y7
      have Y72 : forall c, c < 92 -> Nat.beq c 24 = false -> Nat.beq c 25 = false -> Nat.beq c 26 = false ->
          Nat.beq c 16 = false -> Nat.beq c 27 = false -> y7 (Rc + c) = y2 (Rc + c) := fun c hc f g h1 h2 h3 =>
        (K7 c f g h1 h2 h3).trans (Y6 c hc f)
      have p7 : binV (y7 (Rc + 16)) = P + 1 * W + 1 * rest := by
        rw [yp, Y6 16 (Lt 16 rfl) rfl]
        show binV (y2 (Rc + 13 + 3)) + 1 * rest = _
        rw [f3, p1]
      have c28 : y7 (Rc + 28) = onesL n := by
        rw [Y72 28 (Lt 28 rfl) rfl rfl rfl rfl rfl, fk _ (gR 28 (l1 28 rfl rfl)) (fun _ _ => nb Rc 28 23 rfl),
          k1 _ (nb Rc 28 23 rfl)]
        exact upd_same x _ _
      have st7 : MSt Rc W rest y7 (P + 1 * W + 1 * rest) n :=
        ⟨(Y72 13 (Lt 13 rfl) rfl rfl rfl rfl rfl).trans f0, (Y72 14 (Lt 14 rfl) rfl rfl rfl rfl rfl).trans f1,
          (Y72 15 (Lt 15 rfl) rfl rfl rfl rfl rfl).trans f2, p7, (Y72 17 (Lt 17 rfl) rfl rfl rfl rfl rfl).trans f4,
          (Y72 19 (Lt 19 rfl) rfl rfl rfl rfl rfl).trans ((K2 19 (l1 19 rfl rfl) rfl rfl).trans st.z19),
          (Y72 20 (Lt 20 rfl) rfl rfl rfl rfl rfl).trans ((K2 20 (l1 20 rfl rfl) rfl rfl).trans st.z20),
          (Y72 21 (Lt 21 rfl) rfl rfl rfl rfl rfl).trans ((K2 21 (l1 21 rfl rfl) rfl rfl).trans st.z21),
          yj, yW, yW2, yt, c28⟩
      have kq : forall z, (z < Rc \/ Rc + 92 <= z) -> (z < R4 \/ R6 + 92 <= z) -> y7 z = y2 z := fun z a b =>
        (K7o z a).trans (fr3 z b)
      have o4 : forall z, z < Rc -> z < R4 := fun z h => Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right Rc 92) h4)
      obtain ⟨N9, y9, r9⟩ := cov_loop xs q o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn a1 a2 nx D ps L m A he h4 h5 h6 hPJ hnJ hQ hC
        W rest rI Wc nJ cnt pj qs n (P + 1 * W + 1 * rest) y7 st7
        (cst_tr R4 W 0 y3 y7 c4 (fun c hc => K7o _ (Or.inr (hi4 c hc))))
        (cst_tr R5 W rI y3 y7 c5 (fun c hc => K7o _ (Or.inr (hi5 c hc))))
        (r6_tr R6 Wc y3 y7 c6 (fun c hc => K7o _ (Or.inr (hi6 c hc))))
        ((kq _ (Or.inl hPJ) (Or.inl (o4 _ hPJ))).trans ((K2o _ (Or.inl hPJ)).trans xPJ))
        ((kq _ (Or.inl hnJ) (Or.inl (o4 _ hnJ))).trans ((K2o _ (Or.inl hnJ)).trans xnJ))
        ((kq _ (Or.inl hQ) (Or.inl (o4 _ hQ))).trans ((K2o _ (Or.inl hQ)).trans xQ))
        ((kq _ (Or.inl hC) (Or.inl (o4 _ hC))).trans ((K2o _ (Or.inl hC)).trans xC))
      have R08 := iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _ (iruns_seq xs q _ 1 _ _ _ _ _ _
        (iruns_seq xs q _ N3 _ _ _ _ _ _ R02 R3) R6r) R7) R8
      cases r9 with
      | inr F => exact ⟨_, y9, Or.inr (iruns_seq xs q _ N9 _ _ _ _ _ _ R08 F)⟩
      | inl A9 =>
        obtain ⟨R9, ok9, as9, c9, d4, d5, d6, fr9⟩ := A9
        refine ⟨_, y9, Or.inl ⟨iruns_seq xs q _ N9 _ _ _ _ _ _ R08 R9, fun i hi => ?_, as9, c9, d4, d5, d6, fun z hz => ?_⟩⟩
        · cases i with
          | zero => exact ⟨pc, cv⟩
          | succ i =>
            have t := ok9 i (Nat.lt_of_succ_lt_succ hi)
            have sh : ent xs k (P + 1 * W + 1 * rest) W rest i = ent xs k P W rest (i + 1) := by
              show rdL xs k (P + 1 * W + 1 * rest + i * (W + rest)) W [] = rdL xs k (P + (i + 1) * (W + rest)) W []
              rw [e_ent]
            rw [sh] at t; exact t
        · have a : z < Rc \/ Rc + 92 <= z := by
            cases hz with
            | inl h => exact Or.inl h
            | inr h => exact Or.inr (Nat.le_trans (Nat.le_trans (up R6 l46) (Nat.le_add_right R6 92)) h)
          have b : z < R4 \/ R6 + 92 <= z := by
            cases hz with
            | inl h => exact Or.inl (o4 z h)
            | inr h => exact Or.inr h
          rw [fr9 z hz, kq z a b]; exact K2o z a

end Found.Pnp1462

#print axioms Found.Pnp1462.r6_tr
#print axioms Found.Pnp1462.cov_loop

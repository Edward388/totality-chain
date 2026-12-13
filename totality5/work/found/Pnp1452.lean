/-
  T330 piece 1452. found/Pnp1452 -- the J prelude of check (A) (route (a)-2, PNP_MAP note 91
  progress 97): the J list comes first in the witness (count field at 0, entries from W). Two
  register areas: R3 for the sort check, R2 for the J scan state; the registers Jn, Jt, Jv, Fs, Ps
  and WS lie below R3, and R3 + 92 <= R2. JPreAt: copy W into the two field groups, read the count
  at 0 and turn it into unary in Jn, copy Jn to Jt, copy the position (now W) into the scan group,
  raise the first flag Fs, run the sort check (SortAt of Pnp1446 with count Jt), then pop Jn: if the
  list is empty leave, else raise Jv and read entry 0 into the look-ahead R2 + 23, and leave.
  jpre_run: from empty areas and registers the run rejects or leaves with the J list strictly
  increasing, the scan state JI at bound 0, and the sort group standing after the J list (the start of
  the item list); registers outside the two areas other than Jn, Jt, Jv, Fs, Ps are kept.

  JPreAt, scan_init, jpre_run.
    * JPreAt; jpre_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1451
import found.Pnp1450

namespace Found.Pnp1452

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp irun1_push)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1323 (BUAt Dist4 bu_run)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1430 (fN)
open Found.Pnp1440 (cp1)
open Found.Pnp1446 (jE SortAt sort_run)
open Found.Pnp1447 (JSt)
open Found.Pnp1449 (JI)

structure JPreAt (q : List IIns) (o k R2 R3 WS Jn Jt Jv Fs Ps b1 b2 b3 b4 b5 b6 b7 s1 s2 d1 d2 dc d3 d4 Nn sd e : Nat) :
    Prop where
  c1 : CopyAt q o WS (R3 + 13) (R3 + 14) b1
  c2 : CopyAt q b1 WS (R2 + 13) (R2 + 14) b2
  fl : FldsAt q b2 k (R3 + 13) (fun _ => R3 + 19) 1
  bu : BUAt q (b2 + 25 * 1) (R3 + 19) (R3 + 20) Jn (R3 + 21) b3
  c3 : CopyAt q b3 Jn Jt (R3 + 22) b4
  c4 : CopyAt q b4 (R3 + 16) (R2 + 16) (R2 + 21) b5
  pf : inthI q b5 = some (.base (.push Fs true))
  so : SortAt q (b5 + 1) k R3 Jt Fs Ps b6 s1 s2 d1 d2 dc d3 d4 Nn sd
  p0 : inthI q b6 = some (.base (.pop Jn e b7 b7))
  pv : inthI q b7 = some (.base (.push Jv true))
  f2 : FldsAt q (b7 + 1) k (R2 + 13) (fun _ => R2 + 23) 1
  ex : inthI q (b7 + 1 + 25 * 1) = some (.base (.jmp e))

theorem scan_init (xs : List (List Bool)) (q : List IIns) (b6 b7 e k R2 Jn Jv W P : Nat)
    (p0 : inthI q b6 = some (.base (.pop Jn e b7 b7))) (pv : inthI q b7 = some (.base (.push Jv true)))
    (f2 : FldsAt q (b7 + 1) k (R2 + 13) (fun _ => R2 + 23) 1) (ex : inthI q (b7 + 1 + 25 * 1) = some (.base (.jmp e)))
    (hn : Jn < R2 \/ R2 + 92 <= Jn) (hv : Jv < R2 \/ R2 + 92 <= Jv) (hnv : Nat.beq Jn Jv = false) :
    forall (n : Nat) (y : Nat -> List Bool), y Jn = onesL n -> y Jv = [] -> y (R2 + 13) = onesL W -> y (R2 + 14) = [] ->
      y (R2 + 15) = [] -> binV (y (R2 + 16)) = P -> y (R2 + 17) = [] -> y (R2 + 19) = [] -> y (R2 + 20) = [] ->
      y (R2 + 21) = [] -> y (R2 + 23) = [] ->
      Exists fun N => Exists fun z => IRuns xs q N b6 y e z /\ JI xs k R2 W Jv Jn z P n 0 /\
        forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> Nat.beq i Jv = false -> z i = y i
  | 0, y, yn, yv, _, _, _, _, _, _, _, _, _ =>
    ⟨1, y, irun1_pop_nil xs q b6 Jn e b7 b7 p0 y yn, Or.inr ⟨yv, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun _ _ _ _ => rfl⟩
  | m + 1, y, yn, yv, g0, g1, g2, g3, g4, z19, z20, z21, z23 => by
    have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
    have oR : forall z, (z < R2 \/ R2 + 92 <= z) -> forall c, c < 92 -> Nat.beq (R2 + c) z = false := fun z hz c hc => by
      cases hz with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R2 c))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R2) v)
    have R0 := irun1_pop_cons xs q b6 Jn e b7 b7 p0 y true (onesL m) yn
    have R1 := irun1_push xs q b7 Jv true pv (upd y Jn (onesL m))
    let y1 := upd (upd y Jn (onesL m)) Jv (true :: upd y Jn (onesL m) Jv)
    have K1 : forall i, Nat.beq i Jn = false -> Nat.beq i Jv = false -> y1 i = y i := fun i a b =>
      (upd_other _ Jv i _ b).trans (upd_other y Jn i _ a)
    have K1r : forall c, c < 92 -> y1 (R2 + c) = y (R2 + c) := fun c hc => K1 _ (oR Jn hn c hc) (oR Jv hv c hc)
    obtain ⟨N2, y2, _, R2r, f0, f1, f2', f3, f4, fd, fk⟩ := flds_run xs q (b7 + 1) k (R2 + 13) (fun _ => R2 + 23) W 1 f2
      (fun i j _ hj => by
        show Nat.beq (R2 + 23) (R2 + 13 + j) = false
        rw [Nat.add_assoc]
        exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) R2))
      (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
      (y1 (R2 + 13 + 3)) y1 ((K1r 13 (L 13 rfl)).trans g0) ((K1r 14 (L 14 rfl)).trans g1) ((K1r 15 (L 15 rfl)).trans g2) rfl
      ((K1r 17 (L 17 rfl)).trans g4)
    have R3 := irun1_jmp xs q (b7 + 1 + 25 * 1) e ex y2
    have p3 : binV (y1 (R2 + 13 + 3)) = P := by show binV (y1 (R2 + 16)) = P; rw [K1r 16 (L 16 rfl)]; exact g3
    have gR : forall c, (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R2 + c) (R2 + 13 + j) = false := fun c hc j hj => by
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) hc.1) R2)
    have l1 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> 17 < c /\ c < 92 := fun c a b =>
      ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
    have K2 : forall c, (17 < c /\ c < 92) -> Nat.beq c 23 = false -> y2 (R2 + c) = y (R2 + c) := fun c hc h =>
      (fk _ (gR c hc) (fun _ _ => nb R2 c 23 h)).trans (K1r c hc.2)
    have oR2 : forall z, (z < R2 \/ R2 + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R2 + c) = false := fun z hz c hc =>
      hcd' _ _ (oR z hz c hc)
    have K2o : forall i, (i < R2 \/ R2 + 92 <= i) -> y2 i = y1 i := fun i hi =>
      fk i (fun j hj => by rw [Nat.add_assoc]; exact oR2 i hi (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
        (fun _ _ => oR2 i hi 23 (L 23 rfl))
    have st : JSt xs k R2 W Jv Jn y2 P 0 m := by
      refine ⟨?_, ?_, ?_, f0, f1, f2', ?_, f4, (K2 19 (l1 19 rfl rfl) rfl).trans z19, (K2 20 (l1 20 rfl rfl) rfl).trans z20,
        (K2 21 (l1 21 rfl rfl) rfl).trans z21⟩
      · rw [K2o Jv hv]
        show upd (upd y Jn (onesL m)) Jv (true :: upd y Jn (onesL m) Jv) Jv = true :: []
        rw [upd_same, upd_other y Jn Jv _ (hcd' _ _ hnv), yv]
      · have t := fd 0 (Nat.le_refl 1)
        rw [p3, K1r 23 (L 23 rfl), z23] at t
        exact t
      · rw [K2o Jn hn]
        show upd (upd y Jn (onesL m)) Jv _ Jn = onesL m
        rw [upd_other _ Jv Jn _ hnv]; exact upd_same y Jn (onesL m)
      · show binV (y2 (R2 + 13 + 3)) = P + (0 + 1) * W
        rw [f3, p3]
    exact ⟨_, y2, iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ N2 _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R2r) R3,
      Or.inl ⟨0, m, st, by rw [Nat.zero_add], fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun i a b c => (K2o i a).trans (K1 i b c)⟩

theorem jpre_run (xs : List (List Bool)) (q : List IIns)
    (o k R2 R3 WS Jn Jt Jv Fs Ps b1 b2 b3 b4 b5 b6 b7 s1 s2 d1 d2 dc d3 d4 Nn sd e : Nat)
    (he : JPreAt q o k R2 R3 WS Jn Jt Jv Fs Ps b1 b2 b3 b4 b5 b6 b7 s1 s2 d1 d2 dc d3 d4 Nn sd e)
    (h32 : R3 + 92 <= R2) (hW : WS < R3) (hn : Jn < R3) (ht : Jt < R3) (hv : Jv < R3) (hf : Fs < R3) (hp : Ps < R3)
    (hnt : Nat.beq Jn Jt = false) (hnv : Nat.beq Jn Jv = false) (hnf : Nat.beq Jn Fs = false) (hnp : Nat.beq Jn Ps = false)
    (htv : Nat.beq Jt Jv = false) (htf : Nat.beq Jt Fs = false) (htp : Nat.beq Jt Ps = false)
    (hvf : Nat.beq Jv Fs = false) (hvp : Nat.beq Jv Ps = false) (hpf : Nat.beq Ps Fs = false)
    (W : Nat) (x : Nat -> List Bool) (z2 : forall c, c < 92 -> x (R2 + c) = []) (z3 : forall c, c < 92 -> x (R3 + c) = [])
    (xW : x WS = onesL W) (xn : x Jn = []) (xt : x Jt = []) (xv : x Jv = []) (xf : x Fs = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x e y /\
        (forall i, i + 1 < binV (fN xs k 0 W 0) ->
          binV (jE xs k (0 + 1 * W) W i) < binV (jE xs k (0 + 1 * W) W (i + 1))) /\
        JI xs k R2 W Jv Jn y (0 + 1 * W) (binV (fN xs k 0 W 0)) 0 /\
        binV (y (R3 + 16)) = 0 + 1 * W + binV (fN xs k 0 W 0) * W /\
        forall i, i < R3 -> Nat.beq i Jn = false -> Nat.beq i Jt = false -> Nat.beq i Jv = false ->
          Nat.beq i Fs = false -> Nat.beq i Ps = false -> y i = x i) \/
      IRuns xs q N o x Nn y := by
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have l3 : forall z, z < R3 -> forall c, Nat.beq z (R3 + c) = false := fun z hz c =>
    nb_lt _ _ (Nat.lt_of_lt_of_le hz (Nat.le_add_right R3 c))
  have l3' : forall z, z < R3 -> forall c, Nat.beq (R3 + c) z = false := fun z hz c => hcd' _ _ (l3 z hz c)
  have R32 : R3 <= R2 := Nat.le_trans (Nat.le_add_right R3 92) h32
  have l2 : forall z, z < R3 -> forall c, Nat.beq z (R2 + c) = false := fun z hz c =>
    nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hz R32) (Nat.le_add_right R2 c))
  have l2' : forall z, z < R3 -> forall c, Nat.beq (R2 + c) z = false := fun z hz c => hcd' _ _ (l2 z hz c)
  have x32 : forall d c, d < 92 -> Nat.beq (R3 + d) (R2 + c) = false := fun d c hd =>
    nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd R3) (Nat.le_trans h32 (Nat.le_add_right R2 c)))
  have x23 : forall d c, d < 92 -> Nat.beq (R2 + c) (R3 + d) = false := fun d c hd => hcd' _ _ (x32 d c hd)
  -- 1, 2: copies of W
  obtain ⟨N1, y1, R1, b1v, k1⟩ := cp1 xs q o WS (R3 + 13) (R3 + 14) b1 he.c1 (l3 WS hW 14) (nb R3 13 14 rfl) (l3 WS hW 13)
    (onesL W) x xW (z3 13 (L 13 rfl)) (z3 14 (L 14 rfl))
  have w1 : y1 WS = onesL W := (k1 WS (l3 WS hW 13)).trans xW
  obtain ⟨N2, y2, R2r, b2v, k2⟩ := cp1 xs q b1 WS (R2 + 13) (R2 + 14) b2 he.c2 (l2 WS hW 14) (nb R2 13 14 rfl) (l2 WS hW 13)
    (onesL W) y1 w1 ((k1 _ (x23 13 13 (L 13 rfl))).trans (z2 13 (L 13 rfl)))
    ((k1 _ (x23 13 14 (L 13 rfl))).trans (z2 14 (L 14 rfl)))
  have Y2a : forall c, c < 92 -> Nat.beq c 13 = false -> y2 (R3 + c) = x (R3 + c) := fun c hc h =>
    (k2 _ (x32 c 13 hc)).trans (k1 _ (nb R3 c 13 h))
  have Y2b : forall c, Nat.beq c 13 = false -> y2 (R2 + c) = x (R2 + c) := fun c h =>
    (k2 _ (nb R2 c 13 h)).trans (k1 _ (x23 13 c (L 13 rfl)))
  have Y2o : forall i, i < R3 -> y2 i = x i := fun i hi => (k2 i (l2 i hi 13)).trans (k1 i (l3 i hi 13))
  have v13 : y2 (R3 + 13) = onesL W := (k2 _ (x32 13 13 (L 13 rfl))).trans b1v
  -- 3: the count field onto R3 + 19
  obtain ⟨N3, y3, _, R3r, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q b2 k (R3 + 13) (fun _ => R3 + 19) W 1 he.fl
    (fun i j _ hj => by
      show Nat.beq (R3 + 19) (R3 + 13 + j) = false
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 19)) R3))
    (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
    [] y2 v13 ((Y2a 14 (L 14 rfl) rfl).trans (z3 14 (L 14 rfl))) ((Y2a 15 (L 15 rfl) rfl).trans (z3 15 (L 15 rfl)))
    ((Y2a 16 (L 16 rfl) rfl).trans (z3 16 (L 16 rfl))) ((Y2a 17 (L 17 rfl) rfl).trans (z3 17 (L 17 rfl)))
  have gR : forall c, (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R3 + c) (R3 + 13 + j) = false := fun c hc j hj => by
    rw [Nat.add_assoc]
    exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) hc.1) R3)
  have l1 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> 17 < c /\ c < 92 := fun c a b =>
    ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
  have K3a : forall c, (17 < c /\ c < 92) -> Nat.beq c 19 = false -> y3 (R3 + c) = x (R3 + c) := fun c hc h =>
    (fk _ (gR c hc) (fun _ _ => nb R3 c 19 h)).trans (Y2a c hc.2 (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) hc.1)))
  have K3o : forall i, i < R3 -> y3 i = y2 i := fun i hi =>
    fk i (fun j hj => by rw [Nat.add_assoc]; exact l3 i hi (13 + j)) (fun _ _ => l3 i hi 19)
  have K3b : forall c, y3 (R2 + c) = y2 (R2 + c) := fun c =>
    fk _ (fun j hj => by
        rw [Nat.add_assoc]
        exact x23 (13 + j) c (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
      (fun _ _ => x23 19 c (L 19 rfl))
  have s3 : y3 (R3 + 19) = fN xs k 0 W 0 := by
    have t := fd 0 (Nat.le_refl 1)
    rw [(Y2a 19 (L 19 rfl) rfl).trans (z3 19 (L 19 rfl))] at t
    exact t
  -- 4: the count in unary in Jn
  have hd : Dist4 (R3 + 19) (R3 + 20) Jn (R3 + 21) :=
    ⟨nb R3 19 20 rfl, l3' Jn hn 19, nb R3 19 21 rfl, l3' Jn hn 20, nb R3 20 21 rfl, l3 Jn hn 21⟩
  obtain ⟨N4, y4, _, R4, u19, u20, zJ, u21, k4⟩ := bu_run xs q (b2 + 25 * 1) (R3 + 19) (R3 + 20) Jn (R3 + 21) b3 he.bu hd
    (fN xs k 0 W 0) y3 s3 ((K3a 20 (l1 20 rfl rfl) rfl).trans (z3 20 (L 20 rfl))) ((K3o Jn hn).trans ((Y2o Jn hn).trans xn))
    ((K3a 21 (l1 21 rfl rfl) rfl).trans (z3 21 (L 21 rfl)))
  have K4o : forall i, i < R3 -> Nat.beq i Jn = false -> y4 i = y3 i := fun i hi h =>
    k4 i (l3 i hi 19) (l3 i hi 20) h (l3 i hi 21)
  have K4a : forall c, Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false -> y4 (R3 + c) = y3 (R3 + c) :=
    fun c a b d => k4 _ (nb R3 c 19 a) (nb R3 c 20 b) (l3' Jn hn c) (nb R3 c 21 d)
  have K4b : forall c, y4 (R2 + c) = y3 (R2 + c) := fun c =>
    k4 _ (x23 19 c (L 19 rfl)) (x23 20 c (L 20 rfl)) (l2' Jn hn c) (x23 21 c (L 21 rfl))
  -- 5: copy of the count into Jt
  obtain ⟨N5, y5, R5, tJ, k5⟩ := cp1 xs q b3 Jn Jt (R3 + 22) b4 he.c3 (l3 Jn hn 22) (l3 Jt ht 22) hnt
    (onesL (binV (fN xs k 0 W 0))) y4 zJ ((K4o Jt ht (hcd' _ _ hnt)).trans ((K3o Jt ht).trans ((Y2o Jt ht).trans xt)))
    ((K4a 22 rfl rfl rfl).trans ((K3a 22 (l1 22 rfl rfl) rfl).trans (z3 22 (L 22 rfl))))
  have p5 : binV (y5 (R3 + 16)) = 0 + 1 * W := by
    rw [k5 _ (l3' Jt ht 16), K4a 16 rfl rfl rfl]
    show binV (y3 (R3 + 13 + 3)) = 0 + 1 * W
    rw [f3]; rfl
  -- 6: the position into the scan group
  obtain ⟨N6, y6, R6, p6, k6⟩ := cp1 xs q b4 (R3 + 16) (R2 + 16) (R2 + 21) b5 he.c4 (x32 16 21 (L 16 rfl)) (nb R2 16 21 rfl)
    (x32 16 16 (L 16 rfl)) (y5 (R3 + 16)) y5 rfl
    ((k5 _ (l2' Jt ht 16)).trans ((K4b 16).trans ((K3b 16).trans ((Y2b 16 rfl).trans (z2 16 (L 16 rfl))))))
    ((k5 _ (l2' Jt ht 21)).trans ((K4b 21).trans ((K3b 21).trans ((Y2b 21 rfl).trans (z2 21 (L 21 rfl))))))
  -- 7: the first flag
  have R7 := irun1_push xs q b5 Fs true he.pf y6
  have yFs6 : y6 Fs = [] := by
    rw [k6 Fs (l2 Fs hf 16), k5 Fs (hcd' _ _ htf), K4o Fs hf (hcd' _ _ hnf), K3o Fs hf, Y2o Fs hf]; exact xf
  let y7 := upd y6 Fs (true :: y6 Fs)
  have K7 : forall i, Nat.beq i Fs = false -> y7 i = y6 i := fun i h => upd_other y6 Fs i _ h
  have Y74 : forall c, c < 92 -> y7 (R3 + c) = y4 (R3 + c) := fun c hc => by
    rw [K7 _ (l3' Fs hf c), k6 _ (x32 c 16 hc), k5 _ (l3' Jt ht c)]
  have Y73 : forall c, c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
      y7 (R3 + c) = y3 (R3 + c) := fun c hc a b d => (Y74 c hc).trans (K4a c a b d)
  have yJt7 : y7 Jt = onesL (binV (fN xs k 0 W 0)) := (K7 Jt htf).trans ((k6 Jt (l2 Jt ht 16)).trans tJ)
  have yFs7 : y7 Fs = true :: [] := by show upd y6 Fs (true :: y6 Fs) Fs = true :: []; rw [upd_same, yFs6]
  -- 8: the sort check
  obtain ⟨N8, y8, r8⟩ := sort_run xs q (b5 + 1) k R3 Jt Fs Ps b6 s1 s2 d1 d2 dc d3 d4 Nn sd he.so (Or.inl ht) (Or.inl hf)
    (Or.inl hp) hpf htf htp W (binV (fN xs k 0 W 0)) (0 + 1 * W) y7 yJt7 ((Y73 13 (L 13 rfl) rfl rfl rfl).trans f0)
    ((Y73 14 (L 14 rfl) rfl rfl rfl).trans f1) ((Y73 15 (L 15 rfl) rfl rfl rfl).trans f2)
    (by rw [Y73 16 (L 16 rfl) rfl rfl rfl]; show binV (y3 (R3 + 13 + 3)) = 0 + 1 * W; rw [f3]; rfl)
    ((Y73 17 (L 17 rfl) rfl rfl rfl).trans f4) ((Y74 19 (L 19 rfl)).trans u19) ((Y74 20 (L 20 rfl)).trans u20)
    ((Y74 21 (L 21 rfl)).trans u21) (Or.inr yFs7)
  have R07 := iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _
    (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2r) R3r) R4) R5) R6) R7
  cases r8 with
  | inr F => exact ⟨_, y8, Or.inr (iruns_seq xs q _ N8 _ _ _ _ _ _ R07 F)⟩
  | inl OK =>
  obtain ⟨R8, pos8, _, srt, k8⟩ := OK
  have K8 : forall i, i < R3 -> Nat.beq i Jt = false -> Nat.beq i Fs = false -> Nat.beq i Ps = false ->
      y8 i = y4 i := fun i hi a b d => by
    rw [k8 i (Or.inl hi) a b d, K7 i b, k6 i (l2 i hi 16), k5 i a]
  have r2o : forall c, R3 + 92 <= R2 + c := fun c => Nat.le_trans h32 (Nat.le_add_right R2 c)
  have Y8b : forall c, Nat.beq c 16 = false -> y8 (R2 + c) = y2 (R2 + c) := fun c h => by
    rw [k8 _ (Or.inr (r2o c)) (l2' Jt ht c) (l2' Fs hf c) (l2' Ps hp c), K7 _ (l2' Fs hf c), k6 _ (nb R2 c 16 h),
      k5 _ (l2' Jt ht c), K4b c, K3b c]
  have Z8 : forall c, c < 92 -> Nat.beq c 13 = false -> Nat.beq c 16 = false -> y8 (R2 + c) = [] := fun c hc a b =>
    (Y8b c b).trans ((Y2b c a).trans (z2 c hc))
  have yJn8 : y8 Jn = onesL (binV (fN xs k 0 W 0)) := by
    rw [K8 Jn hn hnt hnf hnp]; exact zJ
  have yJv8 : y8 Jv = [] := by
    rw [K8 Jv hv (hcd' _ _ htv) hvf hvp, K4o Jv hv (hcd' _ _ hnv), K3o Jv hv, Y2o Jv hv]; exact xv
  have p8 : binV (y8 (R2 + 16)) = 0 + 1 * W := by
    rw [k8 _ (Or.inr (r2o 16)) (l2' Jt ht 16) (l2' Fs hf 16) (l2' Ps hp 16), K7 _ (l2' Fs hf 16), p6]; exact p5
  -- 9: the scan state
  obtain ⟨N9, z, R9, ji, k9⟩ := scan_init xs q b6 b7 e k R2 Jn Jv W (0 + 1 * W) he.p0 he.pv he.f2 he.ex
    (Or.inl (Nat.lt_of_lt_of_le hn R32)) (Or.inl (Nat.lt_of_lt_of_le hv R32)) hnv (binV (fN xs k 0 W 0)) y8 yJn8 yJv8
    ((Y8b 13 rfl).trans b2v) (Z8 14 (L 14 rfl) rfl rfl) (Z8 15 (L 15 rfl) rfl rfl) p8 (Z8 17 (L 17 rfl) rfl rfl)
    (Z8 19 (L 19 rfl) rfl rfl) (Z8 20 (L 20 rfl) rfl rfl) (Z8 21 (L 21 rfl) rfl rfl) (Z8 23 (L 23 rfl) rfl rfl)
  refine ⟨_, z, Or.inl ⟨iruns_seq xs q _ N9 _ _ _ _ _ _ (iruns_seq xs q _ N8 _ _ _ _ _ _ R07 R8) R9, srt, ji, ?_,
    fun i hi a b c d f => ?_⟩⟩
  · rw [k9 _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (L 16 rfl) R3) h32)) (l3' Jn hn 16) (l3' Jv hv 16)]
    exact pos8
  · rw [k9 i (Or.inl (Nat.lt_of_lt_of_le hi R32)) a c, K8 i hi b d f, K4o i hi a, K3o i hi, Y2o i hi]

end Found.Pnp1452

#print axioms Found.Pnp1452.scan_init
#print axioms Found.Pnp1452.jpre_run

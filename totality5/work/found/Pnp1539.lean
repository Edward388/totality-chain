/-
  T330 piece 1539. found/Pnp1539 -- the first half of the skeleton entry check of one register
  (route (a)-2, PNP_MAP note 91 progress 172, step (c2-c)): from the node number p in R + 6 it builds
  binV (zB s ++ hi1) + |decC own| in R + 16, where hi1 is the high chunk of the own cell of p and own
  is the own slot of p. ZsAt q o U Z E puts one zero bit in front of Z for every entry of U (three
  instructions); zs_run. SkAAt reads the own cell (OwnAt, Pnp1418), clears its low and length chunks,
  pads the high chunk with s zero bits (from a copy of the s supply R + 12), moves it onto R + 16, reads
  the own slot through ps3 (CpPtrAt) and counts its cells into R + 16 (CntCAt, Pnp1538). ska_run: the
  value of R + 16, the work registers R + 1 .. R + 4, R + 7, R + 8, R + 13 .. R + 15, R + 19, R + 20,
  R + 22 empty, the supplies and the node kept, and every register below R or from R + 23 on kept,
  as are R + 9 .. R + 11, R + 17, R + 18, R + 21.

  ZsAt, SkAAt; zs_run, fr23, gt4, ska_run.
    * ZsAt, SkAAt; zs_run, ska_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1538
import found.Pnp1420
import found.Pnp1418

namespace Found.Pnp1539

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_push irun1_jmp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA CopyAt copy_run app_nil2)
open Found.Pnp1325 (nb)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1420 (MvcAt mvc_run)
open Found.Pnp1418 (CpPtrAt cpptr_run OwnAt own_run)
open Found.Pnp1352 (zB)
open Found.Pnp1338 (decC)
open Found.Pnp1534 (bsel_same)
open Found.Pnp1538 (CntCAt cntc_run)

/-- Zero bits in front of Z, one for every entry of U. -/
structure ZsAt (q : List IIns) (o U Z E : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop U E (o + 1) (o + 1)))
  i1 : inthI q (o + 1) = some (.base (.push Z false))
  i2 : inthI q (o + 2) = some (.base (.jmp o))

theorem zs_run (xs : List (List Bool)) (q : List IIns) (o U Z E : Nat) (he : ZsAt q o U Z E)
    (hUZ : Nat.beq U Z = false) (hZU : Nat.beq Z U = false) :
    forall (l z : List Bool) (x : Nat -> List Bool), x U = l -> x Z = z ->
      Exists fun N => Exists fun y => IRuns xs q N o x E y /\ y Z = zB l.length ++ z /\ y U = [] /\
        forall i, Nat.beq i U = false -> Nat.beq i Z = false -> y i = x i
  | [], z, x, hU, hZ => ⟨1, x, irun1_pop_nil xs q o U E (o + 1) (o + 1) he.i0 x hU, hZ, hU, fun _ _ _ => rfl⟩
  | c :: l, z, x, hU, hZ => by
    have R0 := irun1_pop_cons xs q o U E (o + 1) (o + 1) he.i0 x c l hU
    rw [bsel_same] at R0
    have R1 := irun1_push xs q (o + 1) Z false he.i1 (upd x U l)
    have R2 := irun1_jmp xs q (o + 2) o he.i2 (upd (upd x U l) Z (false :: upd x U l Z))
    have z1 : upd (upd x U l) Z (false :: upd x U l Z) Z = false :: z := by
      rw [upd_same, upd_other x U Z l hZU, hZ]
    have u1 : upd (upd x U l) Z (false :: upd x U l Z) U = l := by
      rw [upd_other _ Z U _ hUZ, upd_same]
    obtain ⟨N, y, R, yz, yu, fr⟩ := zs_run xs q o U Z E he hUZ hZU l (false :: z) _ u1 z1
    refine ⟨_, y, iruns_seq xs q _ N _ _ _ _ _ _ (iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R2) R,
      ?_, yu, fun i iU iZ => (fr i iU iZ).trans ((upd_other _ Z i _ iZ).trans (upd_other x U i l iU))⟩
    rw [yz]
    exact (Found.Pnp1352.zB_cons l.length z)

theorem fr23 (R i k : Nat) (hk : Nat.ble (k + 1) 23 = true) (h : i < R \/ R + 23 <= i) : Nat.beq i (R + k) = false := by
  cases h with
  | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right R k))
  | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true hk) R) hr)

theorem gt4 (R c : Nat) (hc : Nat.ble 5 c = true) : forall j, 1 <= j -> j <= 4 -> Nat.beq (R + c) (R + j) = false :=
  fun _ _ hj => Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true hc)) R)

/-- The first half of the skeleton entry check. -/
structure SkAAt (q : List IIns) (o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 e : Nat)
    (ps0 ps1 ps2 ps3 : List Bool) : Prop where
  ow : OwnAt q o k R a1 e1 a2 e2 a3 o1 ps0 ps1 ps2
  c1 : ClrAt q o1 (R + 13) o2
  c2 : ClrAt q o2 (R + 15) o3
  cp : CopyAt q o3 (R + 12) (R + 22) (R + 20) o4
  zs : ZsAt q o4 (R + 22) (R + 14) o5
  mv : MvcAt q o5 (R + 14) (R + 16) (R + 20) o6 m6
  rd : CpPtrAt q o6 k R 5 15 o7 a7 ps3
  cn : CntCAt q o7 (R + 15) (R + 16) (R + 19) (R + 20) o8
  c3 : ClrAt q o8 (R + 15) e

theorem ska_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 e : Nat)
    (ps0 ps1 ps2 ps3 : List Bool) (he : SkAAt q o k R a1 e1 a2 e2 a3 o1 o2 o3 o4 o5 o6 m6 o7 a7 o8 e ps0 ps1 ps2 ps3)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (h16 : x (R + 16) = []) (h19 : x (R + 19) = []) (h20 : x (R + 20) = []) (h22 : x (R + 22) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\
      binV (y (R + 16)) = binV (zB s ++ rdL xs k (binV (rA ps1 p)) W []) + (decC (rdL xs k (binV (rA ps3 p)) W [])).length /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 22) = [] /\
      y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 6) = p /\
      y (R + 9) = x (R + 9) /\ y (R + 10) = x (R + 10) /\ y (R + 11) = x (R + 11) /\
      y (R + 17) = x (R + 17) /\ y (R + 18) = x (R + 18) /\ y (R + 21) = x (R + 21) /\
      (forall i, i < R \/ R + 23 <= i -> y i = x i) := by
  -- 1. the own cell
  obtain ⟨N1, y1, _, R1, d13, d14, d15, s5, s12, j6, z1, z2, z3, z4, z7, z8, kc1, ko1⟩ :=
    own_run xs q o k R a1 e1 a2 e2 a3 o1 ps0 ps1 ps2 he.ow s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15
  have K1 : forall c, Nat.ble 16 c = true -> y1 (R + c) = x (R + c) := fun c hc =>
    ko1 (R + c) (Or.inr (Nat.add_le_add_left (Nat.le_of_ble_eq_true hc) R))
  -- 2, 3. clear the low and length chunks
  obtain ⟨y2, R2, c13, k2⟩ := clr_run xs q o1 (R + 13) o2 he.c1 _ y1 d13
  obtain ⟨y3, R3, c15, k3⟩ := clr_run xs q o2 (R + 15) o3 he.c2 _ y2 ((k2 _ (nb R 15 13 rfl)).trans d15)
  have K3 : forall c, Nat.beq c 13 = false -> Nat.beq c 15 = false -> y3 (R + c) = y1 (R + c) := fun c a b =>
    (k3 _ (nb R c 15 b)).trans (k2 _ (nb R c 13 a))
  -- 4. a copy of the s supply onto R + 22
  obtain ⟨N4, y4, _, R4, s12', u22, t20, k4⟩ := copy_run xs q o3 (R + 12) (R + 22) (R + 20) o4 he.cp
    (nb R 12 20 rfl) (nb R 22 20 rfl) (nb R 12 22 rfl) (nb R 22 12 rfl) (nb R 20 12 rfl) (onesL s) []
    y3 ((K3 12 rfl rfl).trans s12) ((K3 22 rfl rfl).trans ((K1 22 rfl).trans h22))
    ((K3 20 rfl rfl).trans ((K1 20 rfl).trans h20))
  have K4 : forall c, Nat.beq c 12 = false -> Nat.beq c 22 = false -> Nat.beq c 20 = false -> y4 (R + c) = y3 (R + c) :=
    fun c a b d => k4 _ (nb R c 12 a) (nb R c 22 b) (nb R c 20 d)
  -- 5. pad the high chunk with s zero bits
  obtain ⟨N5, y5, R5, z14, u22', k5⟩ := zs_run xs q o4 (R + 22) (R + 14) o5 he.zs (nb R 22 14 rfl) (nb R 14 22 rfl)
    _ _ y4 u22 ((K4 14 rfl rfl rfl).trans ((K3 14 rfl rfl).trans d14))
  rw [app_nil2, Found.Pnp1326.len_ones1] at z14
  have K5 : forall c, Nat.beq c 22 = false -> Nat.beq c 14 = false -> y5 (R + c) = y4 (R + c) :=
    fun c a b => k5 _ (nb R c 22 a) (nb R c 14 b)
  -- 6. move it onto R + 16
  obtain ⟨N6, y6, _, R6, m14, m16, m20, k6⟩ := mvc_run xs q o5 (R + 14) (R + 16) (R + 20) o6 m6 he.mv
    (nb R 14 20 rfl) (nb R 16 20 rfl) (nb R 14 16 rfl) _ [] y5 z14
    ((K5 16 rfl rfl).trans ((K4 16 rfl rfl rfl).trans ((K3 16 rfl rfl).trans ((K1 16 rfl).trans h16))))
    ((K5 20 rfl rfl).trans t20)
  rw [app_nil2] at m16
  have K6 : forall c, Nat.beq c 14 = false -> Nat.beq c 16 = false -> Nat.beq c 20 = false -> y6 (R + c) = y5 (R + c) :=
    fun c a b d => k6 _ (nb R c 14 a) (nb R c 16 b) (nb R c 20 d)
  have K16 : forall c, Nat.beq c 13 = false -> Nat.beq c 15 = false -> Nat.beq c 12 = false -> Nat.beq c 22 = false ->
      Nat.beq c 20 = false -> Nat.beq c 14 = false -> Nat.beq c 16 = false -> y6 (R + c) = y1 (R + c) :=
    fun c a b d f g h i => (K6 c h i g).trans ((K5 c f h).trans ((K4 c d f g).trans (K3 c a b)))
  -- 7. the own slot onto R + 15
  obtain ⟨N7, y7, _, R7, d15', s5', j6', w1, w2, w3, w4, w7, w8, k7⟩ := cpptr_run xs q o6 k R 5 15 o7 a7 ps3 he.rd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl W p [] y6
    ((K16 1 rfl rfl rfl rfl rfl rfl rfl).trans z1) ((K16 2 rfl rfl rfl rfl rfl rfl rfl).trans z2)
    ((K16 3 rfl rfl rfl rfl rfl rfl rfl).trans z3) ((K16 4 rfl rfl rfl rfl rfl rfl rfl).trans z4)
    ((K16 5 rfl rfl rfl rfl rfl rfl rfl).trans s5) ((K16 6 rfl rfl rfl rfl rfl rfl rfl).trans j6)
    ((K16 7 rfl rfl rfl rfl rfl rfl rfl).trans z7) ((K16 8 rfl rfl rfl rfl rfl rfl rfl).trans z8)
    ((K6 15 rfl rfl rfl).trans ((K5 15 rfl rfl).trans ((K4 15 rfl rfl rfl).trans c15)))
  have K7 : forall c, Nat.ble 5 c = true -> Nat.beq c 7 = false -> Nat.beq c 8 = false -> Nat.beq c 15 = false ->
      y7 (R + c) = y6 (R + c) := fun c hc a b d => k7 _ (gt4 R c hc) (nb R c 7 a) (nb R c 8 b) (nb R c 15 d)
  -- 8. count its cells into R + 16
  obtain ⟨N8, y8, R8, v16, v19, v20, k8⟩ := cntc_run xs q o7 (R + 15) (R + 16) (R + 19) (R + 20) o8 he.cn
    (nb R 16 19 rfl) (nb R 19 16 rfl) (nb R 16 20 rfl) (nb R 20 16 rfl) (nb R 19 20 rfl) (nb R 20 19 rfl)
    (nb R 15 16 rfl) (nb R 16 15 rfl) (nb R 15 19 rfl) (nb R 19 15 rfl) (nb R 15 20 rfl) (nb R 20 15 rfl)
    _ _ y7 d15' ((K7 16 rfl rfl rfl rfl).trans m16)
    ((K7 19 rfl rfl rfl rfl).trans ((K16 19 rfl rfl rfl rfl rfl rfl rfl).trans ((K1 19 rfl).trans h19)))
    ((K7 20 rfl rfl rfl rfl).trans m20)
  have K8 : forall c, Nat.beq c 15 = false -> Nat.beq c 16 = false -> Nat.beq c 19 = false -> Nat.beq c 20 = false ->
      y8 (R + c) = y7 (R + c) := fun c a b d f => k8 _ (nb R c 15 a) (nb R c 16 b) (nb R c 19 d) (nb R c 20 f)
  -- 9. clear what is left of the slot
  obtain ⟨y, R9, c15', k9⟩ := clr_run xs q o8 (R + 15) e he.c3 _ y8 rfl
  have K9 : forall c, Nat.beq c 15 = false -> y (R + c) = y8 (R + c) := fun c a => k9 _ (nb R c 15 a)
  -- the chain of registers 1 .. 8
  have L : forall c, Nat.ble 5 c = false -> 1 <= c -> y (R + c) = y7 (R + c) := fun c h5c h1c => by
    have lt : c < 5 := by
      cases hh : Nat.ble 5 c with
      | true => rw [hh] at h5c; exact nomatch h5c
      | false => exact Nat.gt_of_not_le (fun h => by rw [Nat.ble_eq_true_of_le h] at hh; exact nomatch hh)
    have b15 : Nat.beq c 15 = false := Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_ble_eq_true rfl))
    have b16 : Nat.beq c 16 = false := Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_ble_eq_true rfl))
    have b19 : Nat.beq c 19 = false := Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_ble_eq_true rfl))
    have b20 : Nat.beq c 20 = false := Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_ble_eq_true rfl))
    exact (K9 c b15).trans (K8 c b15 b16 b19 b20)
  have Kall : forall c, Nat.ble 5 c = true -> Nat.beq c 7 = false -> Nat.beq c 8 = false -> Nat.beq c 13 = false ->
      Nat.beq c 15 = false -> Nat.beq c 12 = false -> Nat.beq c 22 = false -> Nat.beq c 20 = false ->
      Nat.beq c 14 = false -> Nat.beq c 16 = false -> Nat.beq c 19 = false -> y (R + c) = y1 (R + c) :=
    fun c h5c a7' a8' a13 a15 a12 a22 a20 a14 a16 a19 =>
      (K9 c a15).trans ((K8 c a15 a16 a19 a20).trans ((K7 c h5c a7' a8' a15).trans (K16 c a13 a15 a12 a22 a20 a14 a16)))
  refine ⟨_, y, iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N8 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _
    (iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
    (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q N1 _ _ _ _ _ _ _ R1 R2) R3) R4) R5) R6) R7) R8) R9,
    ?_, (L 1 rfl (Nat.le_refl 1)).trans w1, (L 2 rfl (Nat.le_of_ble_eq_true rfl)).trans w2,
    (L 3 rfl (Nat.le_of_ble_eq_true rfl)).trans w3, (L 4 rfl (Nat.le_of_ble_eq_true rfl)).trans w4,
    (K9 7 rfl).trans ((K8 7 rfl rfl rfl rfl).trans w7), (K9 8 rfl).trans ((K8 8 rfl rfl rfl rfl).trans w8),
    ?_, ?_, c15', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [K9 16 rfl]; exact v16
  · exact (K9 13 rfl).trans ((K8 13 rfl rfl rfl rfl).trans ((K7 13 rfl rfl rfl rfl).trans ((K6 13 rfl rfl rfl).trans
      ((K5 13 rfl rfl).trans ((K4 13 rfl rfl rfl).trans ((k3 _ (nb R 13 15 rfl)).trans c13))))))
  · exact (K9 14 rfl).trans ((K8 14 rfl rfl rfl rfl).trans ((K7 14 rfl rfl rfl rfl).trans m14))
  · exact (K9 19 rfl).trans v19
  · exact (K9 20 rfl).trans v20
  · exact (K9 22 rfl).trans ((K8 22 rfl rfl rfl rfl).trans ((K7 22 rfl rfl rfl rfl).trans ((K6 22 rfl rfl rfl).trans u22')))
  · exact (K9 5 rfl).trans ((K8 5 rfl rfl rfl rfl).trans s5')
  · exact (K9 12 rfl).trans ((K8 12 rfl rfl rfl rfl).trans ((K7 12 rfl rfl rfl rfl).trans ((K6 12 rfl rfl rfl).trans
      ((K5 12 rfl rfl).trans s12'))))
  · exact (K9 6 rfl).trans ((K8 6 rfl rfl rfl rfl).trans j6')
  · exact (Kall 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (kc1 9 rfl rfl)
  · exact (Kall 10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (kc1 10 rfl rfl)
  · exact (Kall 11 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (kc1 11 rfl rfl)
  · exact (Kall 17 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (K1 17 rfl)
  · exact (Kall 18 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (K1 18 rfl)
  · exact (Kall 21 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans (K1 21 rfl)
  · intro i hi
    have hi16 : i < R \/ R + 16 <= i := by
      cases hi with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 16 <= 23) R) h)
    have fj : forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false := fun j _ hj =>
      fr23 R i j (Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))) hi
    rw [k9 i (fr23 R i 15 rfl hi), k8 i (fr23 R i 15 rfl hi) (fr23 R i 16 rfl hi) (fr23 R i 19 rfl hi) (fr23 R i 20 rfl hi),
      k7 i fj (fr23 R i 7 rfl hi) (fr23 R i 8 rfl hi) (fr23 R i 15 rfl hi),
      k6 i (fr23 R i 14 rfl hi) (fr23 R i 16 rfl hi) (fr23 R i 20 rfl hi),
      k5 i (fr23 R i 22 rfl hi) (fr23 R i 14 rfl hi),
      k4 i (fr23 R i 12 rfl hi) (fr23 R i 22 rfl hi) (fr23 R i 20 rfl hi),
      k3 i (fr23 R i 15 rfl hi), k2 i (fr23 R i 13 rfl hi), ko1 i hi16]

end Found.Pnp1539

#print axioms Found.Pnp1539.zs_run
#print axioms Found.Pnp1539.fr23
#print axioms Found.Pnp1539.gt4
#print axioms Found.Pnp1539.ska_run


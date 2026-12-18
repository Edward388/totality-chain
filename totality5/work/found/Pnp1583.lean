/-
  T330 piece 1583. found/Pnp1583 -- the offset pre-check on the tape (route (a)-2, PNP_MAP note 91
  progress 219, step (c3), offset side of the pre-check CoAt): OffChkAt is HiAt (Pnp1581, the high chunk
  of the cell of the node in R + 6 onto D1), two copies (CopyAt, Pnp1294) of the supply R + 12 onto U1
  and U2, the claim read ClmAt (Pnp1582: for a set flag the high chunk of the claimed node onto D2) and
  the offset compare OffAt (Pnp1579) with p := P (the source field register), v := D2, c := D1.
  offchk_on: with claim cell true :: L the run ends at
  bsel (eqzB (addL false a (zB s ++ hi_L)) (zB s ++ hi_p)) Y Nn, with the node kept in R + 6, T empty and
  every register outside the window other than D1, D2, U1, U2, P, S and T kept. offchk_off: with claim
  cell false :: L the run ends at Zf. offchk_hoffc: a run ending at Y gives the offset equation
  binV a + 2^s binV hi_L = 2^s binV hi_p.

  OffChkAt; offchk_on, offchk_off, offchk_hoffc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1582
import found.Pnp1579
import found.Pnp1295

namespace Found.Pnp1583

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA CopyAt)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1402 (eqzB)
open Found.Pnp1418 (fr16 beqR)
open Found.Pnp1579 (OffAt)
open Found.Pnp1581 (HiAt)
open Found.Pnp1582 (ClmAt ws)

structure OffChkAt (q : List IIns) (o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (ps0 ps1 ps2 : List Bool)
    (f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 : Nat) (a1' e1' a2' e2' a3' c1' c2' c3' m' : Nat)
    (psC ps0' ps1' ps2' : List Bool) : Prop where
  hi : HiAt q o k R a1 e1 a2 e2 a3 c1 c2 c3 D1 T b1 m ps0 ps1 ps2
  u1 : CopyAt q b1 (R + 12) U1 T b2
  u2 : CopyAt q b2 (R + 12) U2 T b3
  cm : ClmAt q b3 k R f1 f0 f2 f3 n1 f4 n2 f5 f6 (o4 + 1) n3 Zf Nc S T D2 a1' e1' a2' e2' a3' c1' c2' c3' m'
    psC ps0' ps1' ps2'
  of : OffAt q o4 U1 U2 D2 D1 P T e Y Nn

theorem sy {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false := Found.Pnp404.beq_symm _ _ h

/-- The common front part: high read of the node and the two supply copies. -/
theorem front (xs : List (List Bool)) (q : List IIns) (o k R D1 U1 U2 T b1 b2 b3 : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (ps0 ps1 ps2 : List Bool)
    (hh : HiAt q o k R a1 e1 a2 e2 a3 c1 c2 c3 D1 T b1 m ps0 ps1 ps2)
    (hu1 : CopyAt q b1 (R + 12) U1 T b2) (hu2 : CopyAt q b2 (R + 12) U2 T b3)
    (oD1 : D1 < R \/ R + 16 <= D1) (oU1 : U1 < R \/ R + 16 <= U1) (oU2 : U2 < R \/ R + 16 <= U2)
    (oT : T < R \/ R + 16 <= T)
    (nD1U1 : Nat.beq D1 U1 = false) (nD1U2 : Nat.beq D1 U2 = false) (nD1T : Nat.beq D1 T = false)
    (nU1U2 : Nat.beq U1 U2 = false) (nU1T : Nat.beq U1 T = false) (nU2T : Nat.beq U2 T = false)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hxD1 : x D1 = []) (hxU1 : x U1 = []) (hxU2 : x U2 = []) (hxT : x T = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x b3 y /\
      y D1 = rdL xs k (binV (rA ps1 p)) W [] /\ y U1 = onesL s /\ y U2 = onesL s /\ y T = [] /\
      y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\
      y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 6) = p /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      (forall i, i < R \/ R + 16 <= i -> Nat.beq i D1 = false -> Nat.beq i U1 = false -> Nat.beq i U2 = false ->
        Nat.beq i T = false -> y i = x i) := by
  obtain ⟨N1, y1, R1, d1, t1, z13, z14, z15, v5, v12, v6, v1, v2, v3, v4, v7, v8, k1⟩ :=
    Found.Pnp1581.hi_run xs q o k R a1 e1 a2 e2 a3 c1 c2 c3 D1 T b1 m ps0 ps1 ps2 hh oD1 oT nD1T s W p x
      g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15 hxD1 hxT
  have yU1 : y1 U1 = [] := by rw [k1 U1 oU1 (sy nD1U1) nU1T]; exact hxU1
  obtain ⟨N2, y2, _, R2, a2', b2', t2, k2⟩ := Found.Pnp1294.copy_run xs q b1 (R + 12) U1 T b2 hu1
    (ws R T 12 rfl oT) nU1T (ws R U1 12 rfl oU1) (fr16 R U1 12 rfl oU1) (fr16 R T 12 rfl oT) _ _ y1 v12 yU1 t1
  have yU2 : y2 U2 = [] := by
    rw [k2 U2 (fr16 R U2 12 rfl oU2) (sy nU1U2) nU2T, k1 U2 oU2 (sy nD1U2) nU2T]; exact hxU2
  obtain ⟨N3, y3, _, R3, a3', b3', t3, k3⟩ := Found.Pnp1294.copy_run xs q b2 (R + 12) U2 T b3 hu2
    (ws R T 12 rfl oT) nU2T (ws R U2 12 rfl oU2) (fr16 R U2 12 rfl oU2) (fr16 R T 12 rfl oT) _ _ y2 a2' yU2 t2
  have w : forall j, Nat.ble (j + 1) 16 = true -> Nat.beq j 12 = false -> y3 (R + j) = y1 (R + j) := fun j hj h => by
    rw [k3 _ (beqR R j 12 h) (ws R U2 j hj oU2) (ws R T j hj oT), k2 _ (beqR R j 12 h) (ws R U1 j hj oU1) (ws R T j hj oT)]
  refine ⟨N1 + (N2 + N3), y3, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3),
    ?_, ?_, ?_, t3, ?_, ?_, ?_, ?_, a3', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k3 D1 (fr16 R D1 12 rfl oD1) nD1U2 nD1T, k2 D1 (fr16 R D1 12 rfl oD1) nD1U1 nD1T]; exact d1
  · rw [k3 U1 (fr16 R U1 12 rfl oU1) nU1U2 nU1T, b2']; exact Found.Pnp1294.app_nil2 _
  · rw [b3']; exact Found.Pnp1294.app_nil2 _
  · rw [w 13 rfl rfl]; exact z13
  · rw [w 14 rfl rfl]; exact z14
  · rw [w 15 rfl rfl]; exact z15
  · rw [w 5 rfl rfl]; exact v5
  · rw [w 6 rfl rfl]; exact v6
  · rw [w 1 rfl rfl]; exact v1
  · rw [w 2 rfl rfl]; exact v2
  · rw [w 3 rfl rfl]; exact v3
  · rw [w 4 rfl rfl]; exact v4
  · rw [w 7 rfl rfl]; exact v7
  · rw [w 8 rfl rfl]; exact v8
  · intro i hi iD iU1 iU2 iT
    rw [k3 i (fr16 R i 12 rfl hi) iU2 iT, k2 i (fr16 R i 12 rfl hi) iU1 iT, k1 i hi iD iT]

theorem offchk_on (xs : List (List Bool)) (q : List IIns) (o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (ps0 ps1 ps2 : List Bool)
    (f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 : Nat) (a1' e1' a2' e2' a3' c1' c2' c3' m' : Nat)
    (psC ps0' ps1' ps2' : List Bool)
    (he : OffChkAt q o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn a1 e1 a2 e2 a3 c1 c2 c3 m ps0 ps1 ps2
      f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 a1' e1' a2' e2' a3' c1' c2' c3' m' psC ps0' ps1' ps2')
    (oD1 : D1 < R \/ R + 16 <= D1) (oD2 : D2 < R \/ R + 16 <= D2) (oU1 : U1 < R \/ R + 16 <= U1)
    (oU2 : U2 < R \/ R + 16 <= U2) (oP : P < R \/ R + 16 <= P) (oS : S < R \/ R + 16 <= S)
    (oT : T < R \/ R + 16 <= T)
    (nD1D2 : Nat.beq D1 D2 = false) (nD1U1 : Nat.beq D1 U1 = false) (nD1U2 : Nat.beq D1 U2 = false)
    (nD1P : Nat.beq D1 P = false) (nD1S : Nat.beq D1 S = false) (nD1T : Nat.beq D1 T = false)
    (nD2U1 : Nat.beq D2 U1 = false) (nD2U2 : Nat.beq D2 U2 = false) (nD2P : Nat.beq D2 P = false)
    (nD2S : Nat.beq D2 S = false) (nD2T : Nat.beq D2 T = false)
    (nU1U2 : Nat.beq U1 U2 = false) (nU1P : Nat.beq U1 P = false) (nU1S : Nat.beq U1 S = false)
    (nU1T : Nat.beq U1 T = false) (nU2P : Nat.beq U2 P = false) (nU2S : Nat.beq U2 S = false)
    (nU2T : Nat.beq U2 T = false) (nPS : Nat.beq P S = false) (nPT : Nat.beq P T = false)
    (nST : Nat.beq S T = false)
    (s W : Nat) (a p L : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hxD1 : x D1 = []) (hxD2 : x D2 = []) (hxU1 : x U1 = []) (hxU2 : x U2 = []) (hxP : x P = a)
    (hxS : x S = []) (hxT : x T = [])
    (hc : rdL xs k (binV (rA psC p)) W [] = true :: L) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (eqzB (addL false a (zB s ++ rdL xs k (binV (rA ps1' L)) W []))
        (zB s ++ rdL xs k (binV (rA ps1 p)) W [])) Y Nn) y /\
      y (R + 6) = p /\ y T = [] /\
      forall i, i < R \/ R + 16 <= i -> Nat.beq i D1 = false -> Nat.beq i D2 = false -> Nat.beq i U1 = false ->
        Nat.beq i U2 = false -> Nat.beq i P = false -> Nat.beq i S = false -> Nat.beq i T = false -> y i = x i := by
  obtain ⟨N3, y3, R3, d3, u31, u32, t3, z13, z14, z15, v5, v12, v6, v1, v2, v3, v4, v7, v8, k3⟩ :=
    front xs q o k R D1 U1 U2 T b1 b2 b3 a1 e1 a2 e2 a3 c1 c2 c3 m ps0 ps1 ps2 he.hi he.u1 he.u2 oD1 oU1 oU2 oT
      nD1U1 nD1U2 nD1T nU1U2 nU1T nU2T s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15 hxD1 hxU1 hxU2 hxT
  have yS : y3 S = [] := by rw [k3 S oS (sy nD1S) (sy nU1S) (sy nU2S) nST]; exact hxS
  have yD2 : y3 D2 = [] := by rw [k3 D2 oD2 (sy nD1D2) nD2U1 nD2U2 nD2T]; exact hxD2
  obtain ⟨N4, y4, R4, d4, a6, _, t4, _, _, _, k4⟩ := Found.Pnp1582.clm_on xs q b3 k R f1 f0 f2 f3 n1 f4 n2 f5 f6
    (o4 + 1) n3 Zf Nc S T D2 a1' e1' a2' e2' a3' c1' c2' c3' m' psC ps0' ps1' ps2' he.cm oS oT oD2
    nST (sy nD2S) nD2T s W p L y3 v1 v2 v3 v4 v5 v12 v6 v7 v8 z13 z14 z15 yS t3 yD2 hc
  have yP : y4 P = a := by
    rw [k4 P oP (sy nD2P) nPS nPT, k3 P oP (sy nD1P) (sy nU1P) (sy nU2P) nPT]; exact hxP
  have yD1 : y4 D1 = rdL xs k (binV (rA ps1 p)) W [] := by rw [k4 D1 oD1 nD1D2 nD1S nD1T]; exact d3
  have yU1 : y4 U1 = onesL s := by rw [k4 U1 oU1 (sy nD2U1) nU1S nU1T]; exact u31
  have yU2 : y4 U2 = onesL s := by rw [k4 U2 oU2 (sy nD2U2) nU2S nU2T]; exact u32
  obtain ⟨N5, y5, R5, t5, k5⟩ := Found.Pnp1579.off_run xs q o4 U1 U2 D2 D1 P T e Y Nn he.of
    (sy nD2U1) nD2U1 (sy nD1U2) nD1U2 nD1U1 (sy nU1P) (sy nU1T) (sy nU1U2) (sy nD2U2) nD2U2
    (sy nU2P) (sy nU2T) (sy nD1P) (sy nD1T) (sy nD2P) nD2P nPT (sy nPT) nD2T (sy nD2T) nD1P nD1D2 nD1T
    (sy nD1D2) a _ _ _ _ y4 yP d4 yD1 yU1 yU2 t4
  rw [Found.Pnp1295.len_ones] at R5
  refine ⟨N3 + (N4 + N5), y5, iruns_seq xs q _ _ _ _ _ _ _ _ R3 (iruns_seq xs q _ _ _ _ _ _ _ _ R4 R5), ?_, t5, ?_⟩
  · rw [k5 (R + 6) (ws R U1 6 rfl oU1) (ws R D2 6 rfl oD2) (ws R U2 6 rfl oU2) (ws R D1 6 rfl oD1)
      (ws R P 6 rfl oP) (ws R T 6 rfl oT)]; exact a6
  · intro i hi iD1 iD2 iU1 iU2 iP iS iT
    rw [k5 i iU1 iD2 iU2 iD1 iP iT, k4 i hi iD2 iS iT, k3 i hi iD1 iU1 iU2 iT]

theorem offchk_off (xs : List (List Bool)) (q : List IIns) (o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (ps0 ps1 ps2 : List Bool)
    (f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 : Nat) (a1' e1' a2' e2' a3' c1' c2' c3' m' : Nat)
    (psC ps0' ps1' ps2' : List Bool)
    (he : OffChkAt q o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn a1 e1 a2 e2 a3 c1 c2 c3 m ps0 ps1 ps2
      f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 a1' e1' a2' e2' a3' c1' c2' c3' m' psC ps0' ps1' ps2')
    (oD1 : D1 < R \/ R + 16 <= D1) (oU1 : U1 < R \/ R + 16 <= U1) (oU2 : U2 < R \/ R + 16 <= U2)
    (oT : T < R \/ R + 16 <= T)
    (nD1U1 : Nat.beq D1 U1 = false) (nD1U2 : Nat.beq D1 U2 = false) (nD1T : Nat.beq D1 T = false)
    (nU1U2 : Nat.beq U1 U2 = false) (nU1T : Nat.beq U1 T = false) (nU2T : Nat.beq U2 T = false)
    (s W : Nat) (p L : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hxD1 : x D1 = []) (hxU1 : x U1 = []) (hxU2 : x U2 = []) (hxT : x T = [])
    (hc : rdL xs k (binV (rA psC p)) W [] = false :: L) :
    Exists fun N => Exists fun y => IRuns xs q N o x Zf y /\
      forall i, i < R \/ R + 16 <= i -> Nat.beq i D1 = false -> Nat.beq i U1 = false -> Nat.beq i U2 = false ->
        Nat.beq i T = false -> y i = x i := by
  obtain ⟨N3, y3, R3, _, _, _, _, _, _, z15, v5, _, v6, v1, v2, v3, v4, v7, v8, k3⟩ :=
    front xs q o k R D1 U1 U2 T b1 b2 b3 a1 e1 a2 e2 a3 c1 c2 c3 m ps0 ps1 ps2 he.hi he.u1 he.u2 oD1 oU1 oU2 oT
      nD1U1 nD1U2 nD1T nU1U2 nU1T nU2T s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15 hxD1 hxU1 hxU2 hxT
  obtain ⟨N4, y4, R4, _, k4⟩ := Found.Pnp1582.clm_off xs q b3 k R f1 f0 f2 f3 n1 f4 n2 f5 f6
    (o4 + 1) n3 Zf Nc S T D2 a1' e1' a2' e2' a3' c1' c2' c3' m' psC ps0' ps1' ps2' he.cm W p L y3
    v1 v2 v3 v4 v5 v6 v7 v8 z15 hc
  refine ⟨N3 + N4, y4, iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4, ?_⟩
  intro i hi iD1 iU1 iU2 iT
  rw [k4 i hi, k3 i hi iD1 iU1 iU2 iT]

/-- A passed offset pre-check gives the offset equation (hoffc). -/
theorem offchk_hoffc (s : Nat) (a hL hp : List Bool)
    (h : eqzB (addL false a (zB s ++ hL)) (zB s ++ hp) = true) :
    binV a + pw 2 s * binV hL = pw 2 s * binV hp :=
  Found.Pnp1579.off_true s a hL hp h

end Found.Pnp1583

#print axioms Found.Pnp1583.sy
#print axioms Found.Pnp1583.front
#print axioms Found.Pnp1583.offchk_on
#print axioms Found.Pnp1583.offchk_off
#print axioms Found.Pnp1583.offchk_hoffc

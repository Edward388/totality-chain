/-
  T330 piece 1582. found/Pnp1582 -- reading the claimed node's high chunk (route (a)-2, PNP_MAP note 91
  progress 218, step (c3), offset side of the pre-check CoAt): ClmAt reads the claim cell of the node in
  R + 6 through the slot bits psC onto R + 15 (CpPtrAt, Pnp1418), pops its flag bit (an empty cell goes
  to Nn, a clear flag to Zf), and for a set flag puts the node aside on S (MvcAt, Pnp1420), moves the
  claim tail L onto R + 6, reads the high chunk of the cell of L onto D (HiAt, Pnp1581), clears R + 6 and
  moves the node back from S. clm_off: with claim cell false :: L the run ends at Zf with R + 15 = L and
  every register outside the window kept. clm_on: with claim cell true :: L it ends at e with D the
  high chunk rdL (rA ps1 L) W of the claimed node, the node back in R + 6, S, T and R + 13 .. R + 15
  empty, and every register outside the window other than D, S and T kept.

  ClmAt; clm_off, clm_on.
    * ClmAt; clm_off, clm_on.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1581

namespace Found.Pnp1582

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1418 (CpPtrAt fr16 beqR)
open Found.Pnp1420 (MvcAt)
open Found.Pnp861 (ClrAt)
open Found.Pnp1581 (HiAt)

structure ClmAt (q : List IIns) (o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (psC ps0 ps1 ps2 : List Bool) : Prop where
  rd : CpPtrAt q o k R 5 15 b1 a0 psC
  fl : Found.Pnp774.inthI q b1 = some (.base (.pop (R + 15) Nn Zf b2))
  sv : MvcAt q b2 (R + 6) S T b3 m1
  ld : MvcAt q b3 (R + 15) (R + 6) T b4 m2
  hi : HiAt q b4 k R a1 e1 a2 e2 a3 c1 c2 c3 D T b5 m ps0 ps1 ps2
  cl : ClrAt q b5 (R + 6) b6
  bk : MvcAt q b6 S (R + 6) T e m3

theorem ws (R i k : Nat) (hk : Nat.ble (k + 1) 16 = true) (h : i < R \/ R + 16 <= i) : Nat.beq (R + k) i = false :=
  Found.Pnp404.beq_symm _ _ (fr16 R i k hk h)

theorem clm_off (xs : List (List Bool)) (q : List IIns) (o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (psC ps0 ps1 ps2 : List Bool)
    (he : ClmAt q o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D a1 e1 a2 e2 a3 c1 c2 c3 m psC ps0 ps1 ps2)
    (W : Nat) (p L : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = []) (h15 : x (R + 15) = [])
    (hc : rdL xs k (binV (rA psC p)) W [] = false :: L) :
    Exists fun N => Exists fun y => IRuns xs q N o x Zf y /\ y (R + 15) = L /\
      forall i, i < R \/ R + 16 <= i -> y i = x i := by
  obtain ⟨N1, y1, _, R1, d1, _, _, _, _, _, _, _, _, k1⟩ := Found.Pnp1418.cpptr_run xs q o k R 5 15 b1 a0 psC he.rd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl W p [] x g1 g2 g3 g4 h5 h6 h7 h8 h15
  rw [hc] at d1
  have R2 := Found.Pnp801.irun1_pop_cons xs q b1 (R + 15) Nn Zf b2 he.fl y1 false L d1
  refine ⟨N1 + 1, upd y1 (R + 15) L, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, upd_same _ _ _, fun i hi => ?_⟩
  rw [upd_other _ _ _ _ (fr16 R i 15 rfl hi)]
  exact k1 i (fun j _ hj => fr16 R i j (Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))) hi)
    (fr16 R i 7 rfl hi) (fr16 R i 8 rfl hi) (fr16 R i 15 rfl hi)

theorem clm_on (xs : List (List Bool)) (q : List IIns) (o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (psC ps0 ps1 ps2 : List Bool)
    (he : ClmAt q o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D a1 e1 a2 e2 a3 c1 c2 c3 m psC ps0 ps1 ps2)
    (hS : S < R \/ R + 16 <= S) (hT : T < R \/ R + 16 <= T) (hD : D < R \/ R + 16 <= D)
    (dST : Nat.beq S T = false) (dSD : Nat.beq S D = false) (dDT : Nat.beq D T = false)
    (s W : Nat) (p L : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hxS : x S = []) (hxT : x T = []) (hxD : x D = [])
    (hc : rdL xs k (binV (rA psC p)) W [] = true :: L) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\
      y D = rdL xs k (binV (rA ps1 L)) W [] /\ y (R + 6) = p /\ y S = [] /\ y T = [] /\
      y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\
      forall i, i < R \/ R + 16 <= i -> Nat.beq i D = false -> Nat.beq i S = false -> Nat.beq i T = false -> y i = x i := by
  have win : forall i, i < R \/ R + 16 <= i -> forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false :=
    fun i hi j _ hj => fr16 R i j (Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))) hi
  obtain ⟨N1, y1, _, R1, d1, s5, s6, w1, w2, w3, w4, w7, w8, k1⟩ := Found.Pnp1418.cpptr_run xs q o k R 5 15 b1 a0 psC he.rd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl W p [] x g1 g2 g3 g4 h5 h6 h7 h8 h15
  rw [hc] at d1
  have gt : forall j i, Nat.ble 9 j = true -> i <= 8 -> Nat.beq j i = false := fun j i a b =>
    Found.Pnp1305.nb_gt j i (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le b) (Nat.le_of_ble_eq_true a))
  have k1' : forall j, Nat.ble 9 j = true -> Nat.ble (j + 1) 16 = true -> Nat.beq j 15 = false -> y1 (R + j) = x (R + j) :=
    fun j a _ c => k1 _ (fun i _ hi4 => beqR R j i (gt j i a (Nat.le_trans hi4 (Nat.le_of_ble_eq_true rfl))))
      (beqR R j 7 (gt j 7 a (Nat.le_succ 7))) (beqR R j 8 (gt j 8 a (Nat.le_refl 8))) (beqR R j 15 c)
  have kx : forall i, i < R \/ R + 16 <= i -> y1 i = x i := fun i hi =>
    k1 i (win i hi) (fr16 R i 7 rfl hi) (fr16 R i 8 rfl hi) (fr16 R i 15 rfl hi)
  have R2 := Found.Pnp801.irun1_pop_cons xs q b1 (R + 15) Nn Zf b2 he.fl y1 true L d1
  -- y2 = upd y1 (R + 15) L
  have u : forall i, Nat.beq i (R + 15) = false -> upd y1 (R + 15) L i = y1 i := fun i h => upd_other _ _ _ _ h
  obtain ⟨N3, y3, _, R3, a3', b3', t3, k3⟩ := Found.Pnp1420.mvc_run xs q b2 (R + 6) S T b3 m1 he.sv (ws R T 6 rfl hT) dST
    (ws R S 6 rfl hS) p [] (upd y1 (R + 15) L) (by rw [u _ (beqR R 6 15 rfl)]; exact s6)
    (by rw [u _ (fr16 R S 15 rfl hS), kx S hS]; exact hxS) (by rw [u _ (fr16 R T 15 rfl hT), kx T hT]; exact hxT)
  obtain ⟨N4, y4, _, R4, a4', b4', t4, k4⟩ := Found.Pnp1420.mvc_run xs q b3 (R + 15) (R + 6) T b4 m2 he.ld
    (ws R T 15 rfl hT) (ws R T 6 rfl hT) (beqR R 15 6 rfl) L []
    y3 (by rw [k3 _ (beqR R 15 6 rfl) (ws R S 15 rfl hS) (ws R T 15 rfl hT)]; exact upd_same _ _ _) a3' t3
  -- registers before the high read
  have p4 : forall j, Nat.ble (j + 1) 16 = true -> Nat.beq j 6 = false -> Nat.beq j 15 = false ->
      y4 (R + j) = y1 (R + j) := fun j hj a b => by
    rw [k4 _ (beqR R j 15 b) (beqR R j 6 a) (ws R T j hj hT), k3 _ (beqR R j 6 a) (ws R S j hj hS) (ws R T j hj hT), u _ (beqR R j 15 b)]
  have q4 : forall i, i < R \/ R + 16 <= i -> Nat.beq i S = false -> Nat.beq i T = false -> y4 i = x i := fun i hi iS iT => by
    rw [k4 i (fr16 R i 15 rfl hi) (fr16 R i 6 rfl hi) iT, k3 i (fr16 R i 6 rfl hi) iS iT, u i (fr16 R i 15 rfl hi), kx i hi]
  have yS4 : y4 S = p ++ [] := by rw [k4 S (fr16 R S 15 rfl hS) (fr16 R S 6 rfl hS) dST]; exact b3'
  obtain ⟨N5, y5, R5, D5, T5, z13, z14, z15, v5, v12, v6, v1, v2, v3, v4, v7, v8, k5⟩ :=
    Found.Pnp1581.hi_run xs q b4 k R a1 e1 a2 e2 a3 c1 c2 c3 D T b5 m ps0 ps1 ps2 he.hi hD hT dDT s W (L ++ []) y4
      (by rw [p4 1 rfl rfl rfl]; exact w1) (by rw [p4 2 rfl rfl rfl]; exact w2) (by rw [p4 3 rfl rfl rfl]; exact w3)
      (by rw [p4 4 rfl rfl rfl]; exact w4) (by rw [p4 5 rfl rfl rfl]; exact s5)
      (by rw [p4 12 rfl rfl rfl, k1' 12 rfl rfl rfl]; exact h12) b4'
      (by rw [p4 7 rfl rfl rfl]; exact w7) (by rw [p4 8 rfl rfl rfl]; exact w8)
      (by rw [p4 13 rfl rfl rfl, k1' 13 rfl rfl rfl]; exact h13) (by rw [p4 14 rfl rfl rfl, k1' 14 rfl rfl rfl]; exact h14) a4'
      (by rw [q4 D hD (Found.Pnp404.beq_symm _ _ dSD) (dDT)]; exact hxD) t4
  obtain ⟨y6, R6, c6, k6⟩ := Found.Pnp861.clr_run xs q b5 (R + 6) b6 he.cl _ y5 rfl
  have yS6 : y6 S = p ++ [] := by
    rw [k6 S (fr16 R S 6 rfl hS), k5 S hS dSD dST]; exact yS4
  have yT6 : y6 T = [] := by rw [k6 T (fr16 R T 6 rfl hT)]; exact T5
  obtain ⟨N7, y7, _, R7, a7', b7', t7, k7⟩ := Found.Pnp1420.mvc_run xs q b6 S (R + 6) T e m3 he.bk dST (ws R T 6 rfl hT)
    (fr16 R S 6 rfl hS) (p ++ []) [] y6 yS6 c6 yT6
  have kk : forall i, Nat.beq i S = false -> Nat.beq i (R + 6) = false -> Nat.beq i T = false -> y7 i = y5 i :=
    fun i a b c => by rw [k7 i a b c, k6 i b]
  refine ⟨N1 + (1 + (N3 + (N4 + (N5 + ((y5 (R + 6)).length + 1 + N7))))), y7,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
      (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7))))),
    ?_, ?_, a7', t7, ?_, ?_, ?_, ?_⟩
  · rw [kk D (Found.Pnp404.beq_symm _ _ dSD) (fr16 R D 6 rfl hD) dDT, D5, Found.Pnp1294.app_nil2]
  · rw [b7', Found.Pnp1294.app_nil2, Found.Pnp1294.app_nil2]
  · rw [kk _ (ws R S 13 rfl hS) (beqR R 13 6 rfl) (ws R T 13 rfl hT)]; exact z13
  · rw [kk _ (ws R S 14 rfl hS) (beqR R 14 6 rfl) (ws R T 14 rfl hT)]; exact z14
  · rw [kk _ (ws R S 15 rfl hS) (beqR R 15 6 rfl) (ws R T 15 rfl hT)]; exact z15
  · intro i hi iD iS iT
    rw [kk i iS (fr16 R i 6 rfl hi) iT, k5 i hi iD iT, q4 i hi iS iT]

end Found.Pnp1582

#print axioms Found.Pnp1582.ws
#print axioms Found.Pnp1582.clm_off
#print axioms Found.Pnp1582.clm_on

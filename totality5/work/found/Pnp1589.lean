/-
  T330 piece 1589. found/Pnp1589 -- the empty claim cell (route (a)-2, PNP_MAP note 91 progress 227):
  offB (Pnp1588) fails on an empty claim cell, so the tape must reject there too. clm_nil: with the claim
  cell empty, ClmAt (Pnp1582) ends at its empty label Nn. offchk_nil: OffChkAt (Pnp1583) with its
  empty-cell label Nc set to the reject label Nn ends at Nn, keeping every register outside the window
  other than D1, U1, U2 and T.

  clm_nil, offchk_nil.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1588

namespace Found.Pnp1589

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1418 (fr16)
open Found.Pnp1582 (ClmAt)
open Found.Pnp1583 (OffChkAt front sy)

theorem clm_nil (xs : List (List Bool)) (q : List IIns) (o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (psC ps0 ps1 ps2 : List Bool)
    (he : ClmAt q o k R b1 a0 b2 b3 m1 b4 m2 b5 b6 e m3 Zf Nn S T D a1 e1 a2 e2 a3 c1 c2 c3 m psC ps0 ps1 ps2)
    (W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = []) (h15 : x (R + 15) = [])
    (hc : rdL xs k (binV (rA psC p)) W [] = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x Nn y /\
      forall i, i < R \/ R + 16 <= i -> y i = x i := by
  obtain ⟨N1, y1, _, R1, d1, _, _, _, _, _, _, _, _, k1⟩ := Found.Pnp1418.cpptr_run xs q o k R 5 15 b1 a0 psC he.rd
    rfl rfl rfl rfl rfl rfl rfl rfl rfl W p [] x g1 g2 g3 g4 h5 h6 h7 h8 h15
  rw [hc] at d1
  have R2 := Found.Pnp801.irun1_pop_nil xs q b1 (R + 15) Nn Zf b2 he.fl y1 d1
  refine ⟨N1 + 1, y1, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, fun i hi => ?_⟩
  exact k1 i (fun j _ hj => fr16 R i j (Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))) hi)
    (fr16 R i 7 rfl hi) (fr16 R i 8 rfl hi) (fr16 R i 15 rfl hi)

theorem offchk_nil (xs : List (List Bool)) (q : List IIns) (o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn : Nat)
    (a1 e1 a2 e2 a3 c1 c2 c3 m : Nat) (ps0 ps1 ps2 : List Bool)
    (f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 : Nat) (a1' e1' a2' e2' a3' c1' c2' c3' m' : Nat)
    (psC ps0' ps1' ps2' : List Bool)
    (he : OffChkAt q o k R D1 D2 U1 U2 P S T b1 b2 b3 o4 e Zf Nc Y Nn a1 e1 a2 e2 a3 c1 c2 c3 m ps0 ps1 ps2
      f1 f0 f2 f3 n1 f4 n2 f5 f6 n3 a1' e1' a2' e2' a3' c1' c2' c3' m' psC ps0' ps1' ps2')
    (hNc : Nc = Nn)
    (oD1 : D1 < R \/ R + 16 <= D1) (oU1 : U1 < R \/ R + 16 <= U1) (oU2 : U2 < R \/ R + 16 <= U2)
    (oT : T < R \/ R + 16 <= T)
    (nD1U1 : Nat.beq D1 U1 = false) (nD1U2 : Nat.beq D1 U2 = false) (nD1T : Nat.beq D1 T = false)
    (nU1U2 : Nat.beq U1 U2 = false) (nU1T : Nat.beq U1 T = false) (nU2T : Nat.beq U2 T = false)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hxD1 : x D1 = []) (hxU1 : x U1 = []) (hxU2 : x U2 = []) (hxT : x T = [])
    (hc : rdL xs k (binV (rA psC p)) W [] = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x Nn y /\
      forall i, i < R \/ R + 16 <= i -> Nat.beq i D1 = false -> Nat.beq i U1 = false -> Nat.beq i U2 = false ->
        Nat.beq i T = false -> y i = x i := by
  have he' := he
  rw [hNc] at he'
  obtain ⟨N3, y3, R3, _, _, _, _, _, _, z15, v5, _, v6, v1, v2, v3, v4, v7, v8, k3⟩ :=
    front xs q o k R D1 U1 U2 T b1 b2 b3 a1 e1 a2 e2 a3 c1 c2 c3 m ps0 ps1 ps2 he.hi he.u1 he.u2 oD1 oU1 oU2 oT
      nD1U1 nD1U2 nD1T nU1U2 nU1T nU2T s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15 hxD1 hxU1 hxU2 hxT
  obtain ⟨N4, y4, R4, k4⟩ := clm_nil xs q b3 k R f1 f0 f2 f3 n1 f4 n2 f5 f6
    (o4 + 1) n3 Zf Nn S T D2 a1' e1' a2' e2' a3' c1' c2' c3' m' psC ps0' ps1' ps2' he'.cm W p y3
    v1 v2 v3 v4 v5 v6 v7 v8 z15 hc
  refine ⟨N3 + N4, y4, iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4, ?_⟩
  intro i hi iD1 iU1 iU2 iT
  rw [k4 i hi, k3 i hi iD1 iU1 iU2 iT]

end Found.Pnp1589

#print axioms Found.Pnp1589.clm_nil
#print axioms Found.Pnp1589.offchk_nil

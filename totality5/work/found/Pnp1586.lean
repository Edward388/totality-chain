/-
  T330 piece 1586. found/Pnp1586 -- the count pre-check with the window restored (route (a)-2,
  PNP_MAP note 91 progress 223): CntChk2At is CntChkAt (Pnp1580: OwnAt, then the value compare of A
  against the low chunk on R + 13) followed by clearing R + 14 and R + 15 on the accepting branch.
  cntchk2_run: the run ends at bsel b E Nn with b the count compare; when b holds, A and R + 13 .. R + 15
  are empty, the supply R + 12, the width R + 5 and the node R + 6 are as before, R + 1 .. R + 4, R + 7,
  R + 8 are empty, R + 9 .. R + 11 are kept, and every register outside the window other than A is kept.
  So the window is ready for the offset pre-check OffChkAt (Pnp1583).

  CntChk2At, cntchk2_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1585
import found.Pnp1424

namespace Found.Pnp1586

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1535 (eqV)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1580 (CntChkAt)

structure CntChk2At (q : List IIns) (o k R a1 e1 a2 e2 a3 e A Y Y2 E Nn : Nat) (ps0 ps1 ps2 : List Bool) : Prop where
  cc : CntChkAt q o k R a1 e1 a2 e2 a3 e A Y Nn ps0 ps1 ps2
  c14 : ClrAt q Y (R + 14) Y2
  c15 : ClrAt q Y2 (R + 15) E

theorem cntchk2_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 e A Y Y2 E Nn : Nat)
    (ps0 ps1 ps2 : List Bool) (he : CntChk2At q o k R a1 e1 a2 e2 a3 e A Y Y2 E Nn ps0 ps1 ps2)
    (hA : A < R \/ R + 16 <= A) (s W : Nat) (p f : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hf : x A = f) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (eqV f (rdL xs k (binV (rA ps0 p)) s [])) E Nn) y /\
      (eqV f (rdL xs k (binV (rA ps0 p)) s []) = true ->
        y A = [] /\ y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\
        y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 6) = p /\
        y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
        (forall c, Nat.ble 9 c = true -> Nat.ble (c + 1) 12 = true -> y (R + c) = x (R + c)) /\
        (forall i, i < R \/ R + 16 <= i -> Nat.beq i A = false -> y i = x i)) := by
  obtain ⟨N1, y1, _, R1, l1, _, _, v5, v12, v6, v1, v2, v3, v4, v7, v8, kc, k1⟩ :=
    Found.Pnp1418.own_run xs q o k R a1 e1 a2 e2 a3 e ps0 ps1 ps2 he.cc.ow s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15
  have a1' : y1 A = f := by rw [k1 A hA]; exact hf
  have d1 : Nat.beq A (R + 13) = false := Found.Pnp1418.fr16 R A 13 rfl hA
  obtain ⟨N2, y2, R2, acc, fr⟩ := Found.Pnp1535.eqv_run xs q e A (R + 13) Y Nn he.cc.eq d1
    (Found.Pnp404.beq_symm A (R + 13) d1) f _ y1 a1' l1
  have outA : forall c, Nat.ble (c + 1) 16 = true -> Nat.beq (R + c) A = false := fun c hc =>
    Found.Pnp1424.outR R (R + 16) (R + c) A (Nat.le_add_right R c)
      (Nat.add_lt_add_left (Nat.le_of_ble_eq_true hc) R) hA
  generalize hb : eqV f (rdL xs k (binV (rA ps0 p)) s []) = b at R2 acc
  cases b with
  | false => exact ⟨N1 + N2, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, fun h => nomatch h⟩
  | true =>
    obtain ⟨ya, y13⟩ := acc rfl
    have R2' : IRuns xs q N2 e y1 Y y2 := R2
    obtain ⟨y3, R3, z14, k3⟩ := clr_run xs q Y (R + 14) Y2 he.c14 (y2 (R + 14)) y2 rfl
    obtain ⟨y4, R4, z15, k4⟩ := clr_run xs q Y2 (R + 15) E he.c15 (y3 (R + 15)) y3 rfl
    have back : forall c, Nat.ble (c + 1) 16 = true -> Nat.beq c 13 = false -> Nat.beq c 14 = false ->
        Nat.beq c 15 = false -> y4 (R + c) = y1 (R + c) := fun c hc c13 c14 c15 => by
      rw [k4 _ (Found.Pnp1418.beqR R c 15 c15), k3 _ (Found.Pnp1418.beqR R c 14 c14),
        fr _ (outA c hc) (Found.Pnp1418.beqR R c 13 c13)]
    refine ⟨N1 + (N2 + ((y2 (R + 14)).length + 1 + ((y3 (R + 15)).length + 1))), y4,
      iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2'
        (iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4)), fun _ => ⟨?_, ?_, ?_, z15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [k4 A (Found.Pnp1418.fr16 R A 15 rfl hA), k3 A (Found.Pnp1418.fr16 R A 14 rfl hA)]; exact ya
    · rw [k4 _ (Found.Pnp1418.beqR R 13 15 rfl), k3 _ (Found.Pnp1418.beqR R 13 14 rfl)]; exact y13
    · rw [k4 _ (Found.Pnp1418.beqR R 14 15 rfl)]; exact z14
    · rw [back 5 rfl rfl rfl rfl]; exact v5
    · rw [back 12 rfl rfl rfl rfl]; exact v12
    · rw [back 6 rfl rfl rfl rfl]; exact v6
    · rw [back 1 rfl rfl rfl rfl]; exact v1
    · rw [back 2 rfl rfl rfl rfl]; exact v2
    · rw [back 3 rfl rfl rfl rfl]; exact v3
    · rw [back 4 rfl rfl rfl rfl]; exact v4
    · rw [back 7 rfl rfl rfl rfl]; exact v7
    · rw [back 8 rfl rfl rfl rfl]; exact v8
    · intro c h9 h12
      have lt12 : c < 12 := Nat.le_of_ble_eq_true h12
      have b16 : Nat.ble (c + 1) 16 = true :=
        Nat.ble_eq_true_of_le (Nat.lt_of_lt_of_le lt12 (Nat.le_of_ble_eq_true (rfl : Nat.ble 12 16 = true)))
      have n13 : Nat.beq c 13 = false := Found.Pnp1305.nb_lt _ _ (Nat.lt_trans lt12 (Nat.lt_succ_self 12))
      have n14 : Nat.beq c 14 = false := Found.Pnp1305.nb_lt _ _
        (Nat.lt_trans lt12 (Nat.le_of_ble_eq_true (rfl : Nat.ble 13 14 = true)))
      have n15 : Nat.beq c 15 = false := Found.Pnp1305.nb_lt _ _
        (Nat.lt_trans lt12 (Nat.le_of_ble_eq_true (rfl : Nat.ble 13 15 = true)))
      rw [back c b16 n13 n14 n15]; exact kc c h9 h12
    · intro i hi iA
      rw [k4 i (Found.Pnp1418.fr16 R i 15 rfl hi), k3 i (Found.Pnp1418.fr16 R i 14 rfl hi),
        fr i iA (Found.Pnp1418.fr16 R i 13 rfl hi)]; exact k1 i hi

end Found.Pnp1586

#print axioms Found.Pnp1586.cntchk2_run

/-
  T330 piece 1581. found/Pnp1581 -- the high chunk of a skeleton cell onto a register (route (a)-2,
  PNP_MAP note 91 progress 217, step (c3), offset side of the pre-check CoAt): HiAt is OwnAt (Pnp1418,
  the chunks of the cell of the node in R + 6 onto R + 13 .. R + 15), two clears of R + 13 and R + 15
  (ClrAt, Pnp861) and the move MvcAt (Pnp1420) of R + 14 onto a register D through a temporary T (D and
  T below R or from R + 16 on). hi_run: from the node bits p in R + 6 and D, T empty, the run ends at e
  with D holding the high chunk rdL (rA ps1 p) W, R + 13 .. R + 15 and the work registers empty, the
  supplies and the node kept, and every register below R or from R + 16 on other than D and T kept.
  Two such reads give hi_(j+1) and hi_u for the offset compare OffAt (Pnp1579).

  HiAt; hi_run.
    * HiAt; hi_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1580
import found.Pnp1420
import found.Pnp861

namespace Found.Pnp1581

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1418 (OwnAt)
open Found.Pnp1420 (MvcAt)
open Found.Pnp861 (ClrAt)

structure HiAt (q : List IIns) (o k R a1 e1 a2 e2 a3 c1 c2 c3 D T e m : Nat) (ps0 ps1 ps2 : List Bool) : Prop where
  ow : OwnAt q o k R a1 e1 a2 e2 a3 c1 ps0 ps1 ps2
  l1 : ClrAt q c1 (R + 13) c2
  l2 : ClrAt q c2 (R + 15) c3
  mv : MvcAt q c3 (R + 14) D T e m

theorem hi_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 c1 c2 c3 D T e m : Nat)
    (ps0 ps1 ps2 : List Bool) (he : HiAt q o k R a1 e1 a2 e2 a3 c1 c2 c3 D T e m ps0 ps1 ps2)
    (hD : D < R \/ R + 16 <= D) (hT : T < R \/ R + 16 <= T) (hDT : Nat.beq D T = false)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hxD : x D = []) (hxT : x T = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\
      y D = rdL xs k (binV (rA ps1 p)) W [] /\ y T = [] /\
      y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\
      y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 6) = p /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      (forall i, i < R \/ R + 16 <= i -> Nat.beq i D = false -> Nat.beq i T = false -> y i = x i) := by
  obtain ⟨N1, y1, _, R1, _, l14, _, w5, w12, w6, w1, w2, w3, w4, w7, w8, _, k1⟩ :=
    Found.Pnp1418.own_run xs q o k R a1 e1 a2 e2 a3 c1 ps0 ps1 ps2 he.ow s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15
  obtain ⟨y2, R2, z13, k2⟩ := Found.Pnp861.clr_run xs q c1 (R + 13) c2 he.l1 _ y1 rfl
  obtain ⟨y3, R3, z15, k3⟩ := Found.Pnp861.clr_run xs q c2 (R + 15) c3 he.l2 _ y2 rfl
  -- distinctness of window registers
  have f : forall a b : Nat, Nat.ble (a + 1) 16 = true -> Nat.ble (b + 1) 16 = true -> Nat.beq a b = false ->
      Nat.beq (R + a) (R + b) = false := fun a b _ _ h => Found.Pnp1418.beqR R a b h
  have d14D : Nat.beq (R + 14) D = false := Found.Pnp404.beq_symm _ _ (Found.Pnp1418.fr16 R D 14 rfl hD)
  have dDT : Nat.beq D T = false := hDT
  have d14T : Nat.beq (R + 14) T = false := Found.Pnp404.beq_symm _ _ (Found.Pnp1418.fr16 R T 14 rfl hT)
  have y314 : y3 (R + 14) = rdL xs k (binV (rA ps1 p)) W [] := by
    rw [k3 _ (f 14 15 rfl rfl rfl), k2 _ (f 14 13 rfl rfl rfl)]; exact l14
  have y3D : y3 D = [] := by
    rw [k3 D (Found.Pnp1418.fr16 R D 15 rfl hD), k2 D (Found.Pnp1418.fr16 R D 13 rfl hD), k1 D hD]; exact hxD
  have y3T : y3 T = [] := by
    rw [k3 T (Found.Pnp1418.fr16 R T 15 rfl hT), k2 T (Found.Pnp1418.fr16 R T 13 rfl hT), k1 T hT]; exact hxT
  obtain ⟨N4, y4, _, R4, a4, b4, t4, k4⟩ := Found.Pnp1420.mvc_run xs q c3 (R + 14) D T e m he.mv d14T dDT d14D
    _ [] y3 y314 y3D y3T
  have keep : forall j, Nat.ble (j + 1) 16 = true -> Nat.beq j 13 = false -> Nat.beq j 14 = false -> Nat.beq j 15 = false ->
      y4 (R + j) = y1 (R + j) := fun j hj a b c => by
    rw [k4 _ (f j 14 hj rfl b) (Found.Pnp1418.fr16 R D j hj hD |> fun h => Found.Pnp404.beq_symm _ _ h)
      (Found.Pnp1418.fr16 R T j hj hT |> fun h => Found.Pnp404.beq_symm _ _ h),
      k3 _ (f j 15 hj rfl c), k2 _ (f j 13 hj rfl a)]
  refine ⟨N1 + ((y1 (R + 13)).length + 1 + ((y2 (R + 15)).length + 1 + N4)), y4,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4)),
    ?_, t4, ?_, a4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b4]; exact Found.Pnp1294.app_nil2 _
  · rw [k4 _ (f 13 14 rfl rfl rfl) (Found.Pnp404.beq_symm _ _ (Found.Pnp1418.fr16 R D 13 rfl hD))
      (Found.Pnp404.beq_symm _ _ (Found.Pnp1418.fr16 R T 13 rfl hT)), k3 _ (f 13 15 rfl rfl rfl)]; exact z13
  · rw [k4 _ (f 15 14 rfl rfl rfl) (Found.Pnp404.beq_symm _ _ (Found.Pnp1418.fr16 R D 15 rfl hD))
      (Found.Pnp404.beq_symm _ _ (Found.Pnp1418.fr16 R T 15 rfl hT))]; exact z15
  · rw [keep 5 rfl rfl rfl rfl]; exact w5
  · rw [keep 12 rfl rfl rfl rfl]; exact w12
  · rw [keep 6 rfl rfl rfl rfl]; exact w6
  · rw [keep 1 rfl rfl rfl rfl]; exact w1
  · rw [keep 2 rfl rfl rfl rfl]; exact w2
  · rw [keep 3 rfl rfl rfl rfl]; exact w3
  · rw [keep 4 rfl rfl rfl rfl]; exact w4
  · rw [keep 7 rfl rfl rfl rfl]; exact w7
  · rw [keep 8 rfl rfl rfl rfl]; exact w8
  · intro i hi iD iT
    rw [k4 i (Found.Pnp1418.fr16 R i 14 rfl hi) iD iT, k3 i (Found.Pnp1418.fr16 R i 15 rfl hi),
      k2 i (Found.Pnp1418.fr16 R i 13 rfl hi), k1 i hi]

end Found.Pnp1581

#print axioms Found.Pnp1581.hi_run

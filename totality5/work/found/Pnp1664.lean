/-
  T330 piece 1664. found/Pnp1664 -- the second skip check only when the second part is not empty
  (route (a)-2, PNP_MAP note 91 progress 312, fix of the defect of progress 311): when the window does
  not reach the next segment (count n2 = 0) the source of that segment may start two segments below,
  and the skip check Sk1Z (Pnp1409) then refuses every witness; but the second list is not read at all
  (decL 0 is empty). Sk1ZZ first copies n2 (register R + 16) into the scratch register R + 6 and drains
  it: an all-zero n2 accepts at once, otherwise the scratch is cleared (one pop loop) and Sk1Z runs.
  clr_run: the pop loop empties a register. sk1zz_run: the gadget ends at bsel (allF n2 || skZ1 ...)
  Y Nn, keeping every register below R + 6 or from R + 14 on. load_win0: with n2 = 0 the load of
  load_winQ (Pnp1379) needs no hypothesis on the second skip field.

  Sk1ZZ; clr_run, sk1zz_run, load_win0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1409
import found.Pnp1379
import found.Pnp1356
import found.Pnp1385
import found.Pnp1231

namespace Found.Pnp1664

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt rA)
open Found.Pnp1393 (nR nR' cp_run)
open Found.Pnp1398 (owz)
open Found.Pnp1354 (allF zero_run)
open Found.Pnp1409 (skZ1 Sk1Z sk1z_run)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1346 (nN appO)
open Found.Pnp743 (Val)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp1320 (srcV srcL srcK)

structure Sk1ZZ (q : List IIns) (o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn : Nat) : Prop where
  c0 : CopyAt q o (R + 16) (R + 6) (R + 7) e1
  z : inthI q e1 = some (.base (.pop (R + 6) Y e1 e2))
  cl : inthI q e2 = some (.base (.pop (R + 6) o1 e2 e2))
  g : Sk1Z q o1 R a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn

/-- The pop loop empties a register. -/
theorem clr_run (xs : List (List Bool)) (q : List IIns) (p a E : Nat)
    (h : inthI q p = some (.base (.pop a E p p))) :
    forall (l : List Bool) (x : Nat -> List Bool), x a = l ->
      Exists fun N => Exists fun y => IRuns xs q N p x E y /\ y a = [] /\ forall i, Nat.beq i a = false -> y i = x i
  | [], x, ha => ⟨1, x, irun1_pop_nil xs q p a E p p h x ha, ha, fun _ _ => rfl⟩
  | b :: l, x, ha => by
    have s0 : IRuns xs q 1 p x p (upd x a l) := by
      cases b with
      | false => exact irun1_pop_cons xs q p a E p p h x false l ha
      | true => exact irun1_pop_cons xs q p a E p p h x true l ha
    obtain ⟨N, y, R, ya, yk⟩ := clr_run xs q p a E h l (upd x a l) (upd_same x a l)
    exact ⟨1 + N, y, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ya, fun i hi => by rw [yk i hi]; exact upd_other x a i l hi⟩

theorem sk1zz_run (xs : List (List Bool)) (q : List IIns) (o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn : Nat)
    (he : Sk1ZZ q o R e1 e2 o1 a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn) (fl dl h0 hi low kb n2 : List Bool) (x : Nat -> List Bool)
    (e0 : x (R + 0) = fl) (e1' : x (R + 1) = dl) (e2' : x (R + 2) = h0) (e3 : x (R + 3) = hi) (e4 : x (R + 4) = low)
    (e5 : x (R + 5) = kb) (e16 : x (R + 16) = n2)
    (hz : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> x (R + k) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (allF n2 || skZ1 fl dl h0 hi low kb) Y Nn) y /\
      forall i, (i < R + 6 \/ R + 14 <= i) -> y i = x i := by
  obtain ⟨N1, y1, _, R1, y6, y7, k1⟩ := cp_run xs q o (R + 16) (R + 6) (R + 7) e1 he.c0
    (nR' R 16 7 rfl) (nR R 6 7 rfl) (nR' R 16 6 rfl) (nR R 6 16 rfl) (nR R 7 16 rfl) n2 x e16 (hz 6 rfl rfl) (hz 7 rfl rfl)
  have K1 : forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> y1 i = x i := k1
  obtain ⟨N2, y2, _, R2, ok2, k2⟩ := zero_run xs q e1 (R + 6) Y e2 he.z n2 y1 y6
  have G : forall i, (i < R + 6 \/ R + 14 <= i) -> Nat.beq i (R + 6) = false /\ Nat.beq i (R + 7) = false :=
    fun i hi => ⟨owz R i 6 rfl rfl hi, owz R i 7 rfl rfl hi⟩
  cases hz2 : allF n2 with
  | true =>
    rw [hz2] at R2
    refine ⟨N1 + N2, y2, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, fun i hi => ?_⟩
    rw [k2 i (G i hi).1]; exact K1 i (G i hi).1 (G i hi).2
  | false =>
    rw [hz2] at R2
    obtain ⟨N3, y3, R3, y36, k3⟩ := clr_run xs q e2 (R + 6) o1 he.cl (y2 (R + 6)) y2 rfl
    have K3 : forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> y3 i = x i := fun i a b => by
      rw [k3 i a, k2 i a]; exact K1 i a b
    have V : forall j, Nat.ble (j + 1) 6 = true -> Nat.ble (j + 1) 7 = true -> y3 (R + j) = x (R + j) := fun j hj hj' =>
      K3 _ (nR R j 6 hj) (nR R j 7 hj')
    have Z : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> y3 (R + k) = [] := fun k a b => by
      cases h6 : Nat.beq (R + k) (R + 6) with
      | true => rw [Found.Pnp1279.eq_of_beq _ _ h6]; exact y36
      | false =>
        cases h7 : Nat.beq (R + k) (R + 7) with
        | true =>
          rw [Found.Pnp1279.eq_of_beq _ _ h7, k3 _ (nR' R 7 6 rfl), k2 _ (nR' R 7 6 rfl)]; exact y7
        | false => rw [K3 _ h6 h7]; exact hz k a b
    obtain ⟨N4, y4, _, R4, k4⟩ := sk1z_run xs q o1 R a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn he.g fl dl h0 hi low kb y3
      ((V 0 rfl rfl).trans e0) ((V 1 rfl rfl).trans e1') ((V 2 rfl rfl).trans e2') ((V 3 rfl rfl).trans e3) ((V 4 rfl rfl).trans e4)
      ((V 5 rfl rfl).trans e5) Z
    refine ⟨N1 + (N2 + (N3 + N4)), y4, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2
      (iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4)), fun i hi => ?_⟩
    rw [k4 i hi]; exact K3 i (G i hi).1 (G i hi).2

/-- With an empty second part the load needs no hypothesis on the second skip field. -/
theorem load_win0 (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat)
    (hc : c.regs r = []) (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool)) (j0 j1 : Nat)
    (hk0 : srcV b H w r 0 = none \/ binV k0 = (nthP (H w) r).1 - srcK b H w r 0)
    (hl0 : l0 = appO (srcL b H vals w r 0) (nN j0)) (hl1 : l1 = appO (srcL b H vals w r 1) (nN j1))
    (hz : binV n2 = 0) (hn : binV n1 + binV n2 = (nthP (H w) r).2)
    (h1 : (nthP (H w) r).1 + binV n1 <= (segI b (nthP (H w) r).1 + 1) * b) (h3 : binV n2 <= b) :
    rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) =
      (Found.Pnp746.winCfg c b H vals w).regs r := by
  have v := Found.Pnp1385.binV_bitsW ((segI b (nthP (H w) r).1 + 1) * b - srcK b H w r 1 + 1)
    ((segI b (nthP (H w) r).1 + 1) * b - srcK b H w r 1) (Found.Pnp1231.pw_lt _ |> fun t => Nat.lt_trans (Nat.lt_succ_self _) t)
  have e := Found.Pnp1379.load_winQ c b hb H vals w r hc k0 n1 _ n2 l0 l1 j0 j1 hk0 (Or.inr v) hl0 hl1 hn h1
    (fun h => absurd (hz ▸ h) (Nat.lt_irrefl 0)) h3
  rw [hz] at e
  rw [hz]
  exact e

end Found.Pnp1664

#print axioms Found.Pnp1664.clr_run
#print axioms Found.Pnp1664.sk1zz_run
#print axioms Found.Pnp1664.load_win0

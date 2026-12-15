/-
  T330 piece 1501. found/Pnp1501 -- comparing the pc register with a pc cell of the table (route
  (a)-2, PNP_MAP note 91 progress 132, part (b) of progress 131): the end pc hypothesis hpc of
  Pnp1492.pad_all and Pnp1496.tv_F2 is checked by reading the pc cell of a node through the
  pointer of its node bits (PtrAt of Pnp1343, W bits onto D), turning the bits into a unary count
  (BUAt of Pnp1323, onto m) and comparing that count with the simulated pc register u (EqBAt of
  Pnp1353). PcEqAt places the three gadgets. pceq_run: the run ends at Y when the pc register holds
  onesL of the value of the cell and at Nn otherwise; the supply and the pointer registers are
  restored, D and the temporaries are empty, and every other register is kept. pceq_sound: when it
  accepts, the pc register held onesL of the cell value.

  PcEqAt; pceq_run, pceq_sound.
    * PcEqAt; pceq_run, pceq_sound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1500
import found.Pnp1353

namespace Found.Pnp1501

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1323 (BUAt Dist4 bu_run)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1353 (eqB eqB_sound EqBAt eqb_run)

/-- The pc compare: pointer read of the pc cell, binary to unary, compare with u. -/
structure PcEqAt (q : List IIns) (o k S G P D t m v u a1 a2 Y Nn : Nat) (ps : List Bool) : Prop where
  rd : PtrAt q o k S G P D a1 ps
  bu : BUAt q a1 D t m v a2
  eq : EqBAt q a2 m u Y Nn

/-- The run of the pc compare. -/
theorem pceq_run (xs : List (List Bool)) (q : List IIns) (o k S G P D t m v u a1 a2 Y Nn : Nat) (ps : List Bool)
    (he : PcEqAt q o k S G P D t m v u a1 a2 Y Nn ps)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (hd4 : Dist4 D t m v)
    (hT : forall i, i = t \/ i = m \/ i = v \/ i = u ->
      (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) /\ Nat.beq i S = false /\ Nat.beq i P = false)
    (huD : Nat.beq u D = false) (hut : Nat.beq u t = false) (hum : Nat.beq u m = false) (huv : Nat.beq u v = false)
    (W : Nat) (p U : List Bool) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = p) (hd : x D = []) (ht : x t = []) (hm : x m = []) (hv : x v = [])
    (hu : x u = U) :
    Exists fun N => Exists fun y =>
      N <= 7 * p.length + 2 + ps.length + (21 * W + 3 + 6 * (p.length + ps.length)) +
          (p.length + ps.length + W + 1) + (p.length + 1) +
        (10 * binV (rdL xs k (binV (rA ps p)) W []) + 8 * (rdL xs k (binV (rA ps p)) W []).length + 2) +
        (2 * (onesL (binV (rdL xs k (binV (rA ps p)) W []))).length + 2) /\
      IRuns xs q N o x (bsel (eqB (onesL (binV (rdL xs k (binV (rA ps p)) W []))) U) Y Nn) y /\
      (eqB (onesL (binV (rdL xs k (binV (rA ps p)) W []))) U = true -> y m = [] /\ y u = []) /\
      y S = onesL W /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      y P = [] /\ y D = [] /\ y t = [] /\ y v = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i S = false -> Nat.beq i P = false -> Nat.beq i t = false -> Nat.beq i m = false ->
        Nat.beq i v = false -> Nat.beq i u = false -> y i = x i) := by
  obtain ⟨N1, y1, b1, R1, s1, g1, g2, g3, g4, p1, d1, k1⟩ :=
    ptr_run xs q o k S G P D a1 ps he.rd hD hSD hS hP hPD hPS W p [] x h0 h1 h2 h3 h4 hp hd
  have hT' := hT t (Or.inl rfl)
  have hM' := hT m (Or.inr (Or.inl rfl))
  have hV' := hT v (Or.inr (Or.inr (Or.inl rfl)))
  have hU' := hT u (Or.inr (Or.inr (Or.inr rfl)))
  have y1t : y1 t = [] := by rw [k1 t hT'.1 (hcd' t D hd4.st) hT'.2.1 hT'.2.2]; exact ht
  have y1m : y1 m = [] := by rw [k1 m hM'.1 (hcd' m D hd4.su) hM'.2.1 hM'.2.2]; exact hm
  have y1v : y1 v = [] := by rw [k1 v hV'.1 (hcd' v D hd4.sv) hV'.2.1 hV'.2.2]; exact hv
  have y1u : y1 u = U := by rw [k1 u hU'.1 huD hU'.2.1 hU'.2.2]; exact hu
  obtain ⟨N2, z, b2, R2, zD, zt, zm, zv, zk⟩ :=
    bu_run xs q a1 D t m v a2 he.bu hd4 (rdL xs k (binV (rA ps p)) W []) y1 d1 y1t y1m y1v
  have zu : z u = U := by rw [zk u huD hut hum huv]; exact y1u
  obtain ⟨N3, y, b3, R3, ya, yk⟩ :=
    eqb_run xs q a2 m u Y Nn he.eq (hcd' m u hum) (onesL (binV (rdL xs k (binV (rA ps p)) W []))) U z zm zu
  have km : forall i, Nat.beq i D = false -> Nat.beq i t = false -> Nat.beq i m = false -> Nat.beq i v = false ->
      Nat.beq i u = false -> y i = y1 i := fun i a b c d e => by rw [yk i c e]; exact zk i a b c d
  have md : Nat.beq m D = false := hcd' m D hd4.su
  have mt : Nat.beq m t = false := hcd' m t hd4.tu
  have mv : Nat.beq m v = false := hd4.uv
  refine ⟨N1 + N2 + N3, y, ?_, iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3,
    ya, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.add_le_add b1 b2) b3
  · rw [yk S (hcd' S m hM'.2.1) (hcd' S u hU'.2.1), zk S hSD (hcd' S t hT'.2.1) (hcd' S m hM'.2.1) (hcd' S v hV'.2.1)]
    exact s1
  · rw [yk _ (hcd' _ m (hM'.1 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ u (hU'.1 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl))),
      zk _ (hcd' _ D (hD 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ t (hT'.1 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ m (hM'.1 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ v (hV'.1 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))]
    exact g1
  · rw [yk _ (hcd' _ m (hM'.1 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ u (hU'.1 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))),
      zk _ (hcd' _ D (hD 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ t (hT'.1 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ m (hM'.1 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ v (hV'.1 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))]
    exact g2
  · rw [yk _ (hcd' _ m (hM'.1 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ u (hU'.1 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl))),
      zk _ (hcd' _ D (hD 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ t (hT'.1 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ m (hM'.1 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
        (hcd' _ v (hV'.1 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))]
    exact g3
  · rw [yk _ (hcd' _ m (hM'.1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
        (hcd' _ u (hU'.1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4))),
      zk _ (hcd' _ D (hD 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
        (hcd' _ t (hT'.1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
        (hcd' _ m (hM'.1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
        (hcd' _ v (hV'.1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))]
    exact g4
  · rw [yk P (hcd' P m hM'.2.2) (hcd' P u hU'.2.2), zk P hPD (hcd' P t hT'.2.2) (hcd' P m hM'.2.2) (hcd' P v hV'.2.2)]
    exact p1
  · rw [yk D (hcd' D m md) (hcd' D u huD)]; exact zD
  · rw [yk t (hcd' t m mt) (hcd' t u hut)]; exact zt
  · rw [yk v (hcd' v m mv) (hcd' v u huv)]; exact zv
  · intro i a b c d e f g h
    rw [km i b e f g h]; exact k1 i a b c d

/-- An accepted pc compare: the pc register held the value of the pc cell. -/
theorem pceq_sound (xs : List (List Bool)) (k W : Nat) (ps p U : List Bool)
    (h : eqB (onesL (binV (rdL xs k (binV (rA ps p)) W []))) U = true) :
    U = onesL (binV (rdL xs k (binV (rA ps p)) W [])) :=
  (eqB_sound _ _ h).symm

end Found.Pnp1501

#print axioms Found.Pnp1501.pceq_run
#print axioms Found.Pnp1501.pceq_sound

/-
  T330 piece 1355. found/Pnp1355 -- reading and checking a claim entry (route (a)-2, step (viii),
  PNP_MAP note 91 progress 50): the claim table entry of a block, a register and a window segment is
  read through a pointer, exactly like a source list (PtrAt, Pnp1343: the field register P holds the
  block number, the constant bits ps name the register and the segment, and W bits are read from
  position binV (rA ps p) onto D), and is then checked against the source node held in register w
  (ClmAt, Pnp1354). ClaimAt q o k S G P D w m ps Y Nn places the pointer read at o and the check at m.
  claim_run: it ends at Y when clmB holds for the read entry and the node in w, and at Nn otherwise;
  the step count is the pointer read bound plus 2 |entry| + |w| + 3; the supply S is kept, the reader
  group and P are empty, D and w are empty when it accepts, and every other register is kept).

  ClaimAt; claim_run.
    * ClaimAt; claim_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1343
import found.Pnp1354

namespace Found.Pnp1355

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1354 (clmB ClmAt clm_run)
open Found.Pnp70 (bsel)

structure ClaimAt (q : List IIns) (o k S G P D w m : Nat) (ps : List Bool) (Y Nn : Nat) : Prop where
  pa : PtrAt q o k S G P D m ps
  cl : ClmAt q m D w Y Nn

/-- Reading a claim entry through a pointer and checking it against the source node in w. -/
theorem claim_run (xs : List (List Bool)) (q : List IIns) (o k S G P D w m : Nat) (ps : List Bool) (Y Nn : Nat)
    (he : ClaimAt q o k S G P D w m ps Y Nn)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (hwG : forall j, 1 <= j -> j <= 4 -> Nat.beq w (G + j) = false) (hDw : Nat.beq D w = false)
    (hwS : Nat.beq w S = false) (hwP : Nat.beq w P = false)
    (W : Nat) (p lw : List Bool) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = p) (hd : x D = []) (hw : x w = lw) :
    Exists fun N => Exists fun y => N <= 7 * p.length + 2 + ps.length + (21 * W + 3 + 6 * (p.length + ps.length)) +
        (p.length + ps.length + W + 1) + (p.length + 1) +
        (2 * (rdL xs k (binV (rA ps p)) W []).length + lw.length + 3) /\
      IRuns xs q N o x (bsel (clmB (rdL xs k (binV (rA ps p)) W []) lw) Y Nn) y /\
      y S = onesL W /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\ y P = [] /\
      (clmB (rdL xs k (binV (rA ps p)) W []) lw = true -> y D = [] /\ y w = []) /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i S = false -> Nat.beq i P = false -> Nat.beq i w = false -> y i = x i) := by
  obtain ⟨N1, y1, b1, R1, s1, g1, g2, g3, g4, pP, dD, k1⟩ :=
    ptr_run xs q o k S G P D m ps he.pa hD hSD hS hP hPD hPS W p [] x h0 h1 h2 h3 h4 hp hd
  have y1w : y1 w = lw := by rw [k1 w hwG (hcd' w D hDw) hwS hwP]; exact hw
  obtain ⟨N2, y2, b2, R2, ok, k2⟩ :=
    clm_run xs q m D w Y Nn he.cl hDw (rdL xs k (binV (rA ps p)) W []) lw y1 dD y1w
  have hSw : Nat.beq S w = false := hcd' S w hwS
  have hPw : Nat.beq P w = false := hcd' P w hwP
  have kk : forall i, Nat.beq i D = false -> Nat.beq i w = false -> y2 i = y1 i := k2
  refine ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, ?_, ?_, ?_, ?_, ?_, ?_, ok, ?_⟩
  · rw [kk S hSD hSw]; exact s1
  · rw [kk (G + 1) (hcd' _ _ (hD 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))
      (hcd' _ _ (hwG 1 (Nat.le_refl 1) (Nat.le_of_ble_eq_true rfl)))]; exact g1
  · rw [kk (G + 2) (hcd' _ _ (hD 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
      (hcd' _ _ (hwG 2 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))]; exact g2
  · rw [kk (G + 3) (hcd' _ _ (hD 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))
      (hcd' _ _ (hwG 3 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))]; exact g3
  · rw [kk (G + 4) (hcd' _ _ (hD 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))
      (hcd' _ _ (hwG 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 4)))]; exact g4
  · rw [kk P hPD hPw]; exact pP
  · intro i hG hiD hiS hiP hiw
    rw [kk i hiD hiw]; exact k1 i hG hiD hiS hiP

end Found.Pnp1355

#print axioms Found.Pnp1355.claim_run

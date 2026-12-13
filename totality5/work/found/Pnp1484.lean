/-
  T330 piece 1484. found/Pnp1484 -- the zero node check (route (a)-2, PNP_MAP note 91 progress 112):
  the field off of the record condition (Pnp1483.ent_lck) needs the own cells of node 0 to be 0 bits,
  and no earlier part of the checker looks at them. ZCellAt is the check for one slot ps: read W bits
  at the pointer of node 0 (Pnp1343.PtrAt with an empty node register) into D, then drain D while its
  bits are false (Pnp1354.zero_run), ending at E when all bits are 0 and at Nn otherwise. zcell_run:
  the run of the check, within the pointer read bound plus W + 1 steps, with D empty when it accepts.
  allF_rdL and zcell_sound: when it accepts, the W bits from the cell position of node 0 are false,
  which is the hypothesis hz of ent_lck.

  ZCellAt; allF_rdL, zcell_sound, zcell_run.
    * ZCellAt; zcell_sound, zcell_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1483

namespace Found.Pnp1484

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1354 (allF zero_run)

/-- The zero node check of one slot: pointer read of node 0, then drain while false. -/
structure ZCellAt (q : List IIns) (o k S G P D e E Nn : Nat) (ps : List Bool) : Prop where
  rd : PtrAt q o k S G P D e ps
  zr : inthI q e = some (.base (.pop D E e Nn))

theorem allF_rdL (xs : List (List Bool)) (k : Nat) : forall (w pos : Nat) (acc : List Bool),
    allF (rdL xs k pos w acc) = true -> (forall i, i < w -> rb xs k (pos + i) = false) /\ allF acc = true
  | 0, _, _, h => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), h⟩
  | w + 1, pos, acc, h => by
    obtain ⟨h1, h2⟩ := allF_rdL xs k w (pos + 1) (rb xs k pos :: acc) h
    cases hb : rb xs k pos with
    | true => rw [hb] at h2; exact Bool.noConfusion h2
    | false =>
      rw [hb] at h2
      refine ⟨fun i hi => ?_, h2⟩
      cases i with
      | zero => exact hb
      | succ i =>
        have e : pos + (i + 1) = pos + 1 + i := by rw [Nat.add_assoc, Nat.add_comm 1 i]
        rw [e]; exact h1 i (Nat.lt_of_succ_lt_succ hi)

/-- An accepted check gives the zero node cells. -/
theorem zcell_sound (xs : List (List Bool)) (k W : Nat) (ps : List Bool)
    (h : allF (rdL xs k (binV (rA ps [])) W []) = true) :
    forall i, i < W -> rb xs k (binV (rA ps []) + i) = false :=
  (allF_rdL xs k W _ [] h).1

/-- The run of the zero node check. -/
theorem zcell_run (xs : List (List Bool)) (q : List IIns) (o k S G P D e E Nn : Nat) (ps : List Bool)
    (he : ZCellAt q o k S G P D e E Nn ps)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (W : Nat) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = []) (hd : x D = []) :
    Exists fun N => Exists fun y => N <= 7 * 0 + 2 + ps.length + (21 * W + 3 + 6 * (0 + ps.length)) +
        (0 + ps.length + W + 1) + (0 + 1) + (W + 1) /\
      IRuns xs q N o x (bsel (allF (rdL xs k (binV (rA ps [])) W [])) E Nn) y /\
      (allF (rdL xs k (binV (rA ps [])) W []) = true -> y D = []) /\
      y S = onesL W /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\ y P = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i S = false -> Nat.beq i P = false -> y i = x i) := by
  obtain ⟨N1, y1, b1, R1, s1, g1, g2, g3, g4, p1, d1, k1⟩ :=
    ptr_run xs q o k S G P D e ps he.rd hD hSD hS hP hPD hPS W [] [] x h0 h1 h2 h3 h4 hp hd
  obtain ⟨N2, y2, b2, R2, z2, k2⟩ := zero_run xs q e D E Nn he.zr _ y1 d1
  rw [Found.Pnp1339.len_rdL] at b2
  have kD : forall i, Nat.beq i D = false -> y2 i = y1 i := k2
  have nSD : Nat.beq S D = false := hSD
  have nDS : forall j, 1 <= j -> j <= 4 -> Nat.beq (G + j) D = false := fun j a b => Found.Pnp1289.hcd' _ _ (hD j a b)
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  refine ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 o e _ x y1 y2 R1 R2, z2, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i hg hiD hiS hiP => by rw [kD i hiD]; exact k1 i hg hiD hiS hiP⟩
  · rw [kD S nSD]; exact s1
  · rw [kD _ (nDS 1 l1 (Nat.le_of_ble_eq_true rfl))]; exact g1
  · rw [kD _ (nDS 2 l2 (Nat.le_of_ble_eq_true rfl))]; exact g2
  · rw [kD _ (nDS 3 l3 (Nat.le_of_ble_eq_true rfl))]; exact g3
  · rw [kD _ (nDS 4 l4 (Nat.le_refl 4))]; exact g4
  · rw [kD P hPD]; exact p1

end Found.Pnp1484

#print axioms Found.Pnp1484.allF_rdL
#print axioms Found.Pnp1484.zcell_sound
#print axioms Found.Pnp1484.zcell_run

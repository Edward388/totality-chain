/-
  T330 piece 1345. found/Pnp1345 -- loading every simulated register of a block from records with
  pointers (route (a)-2, step (viii), PNP_MAP note 91 progress 47, part (i)): Pnp1341 for the records
  of Pnp1344. Each record is six fields of width w, so record r starts at bR p0 w r = p0 + r (6 w), and
  the source lists are read through pointers made with the slot bits psF r of the register. LoadAll q
  o k R T Nn s psF places the T loaders 390 + 2 s instructions apart (s the number of slot bits); the invariant LI also keeps the second reader group R + 19 .. R + 22 empty.
  load_all: from LI 0 the loaders either reach o + 390 T with LI T or leave to Nn, with cost plus
  potential at most the sum of costR over the records plus the potential at the start).

  bR, winF, okR, costR, LI, LoadAll; e_bR, load_step, load_all.
    * bR, winF, okR, costR, LI, LoadAll; load_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1344
import found.Pnp1341

namespace Found.Pnp1345

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be)
open Found.Pnp1326 (be_lt)
open Found.Pnp1338 (validB decC)
open Found.Pnp1339 (fldA loadB below)
open Found.Pnp1344 (RecAtP lstP pB rec_runP)
open Found.Pnp1341 (sep below2)
open Found.Pnp1333 (sumN)
open Found.Pnp1340 (chain_potX)
open Found.Pnp70 (bsel)

/-- The start of record r. -/
def bR (p0 w r : Nat) : Nat := p0 + r * (6 * w)

/-- The window register a record describes. -/
def winF (xs : List (List Bool)) (k b w W : Nat) (ps : List Bool) : List Bool :=
  rA (decL (binV (fldA xs k b w 3)) (dropC (binV (fldA xs k b w 2)) (decC (lstP xs k b w W 5 ps))))
    (rA (decL (binV (fldA xs k b w 1)) (dropC (binV (fldA xs k b w 0)) (decC (lstP xs k b w W 4 ps)))) [])

/-- Both lists of a record are valid cell codes. -/
def okR (xs : List (List Bool)) (k b w W : Nat) (ps : List Bool) : Bool :=
  validB (lstP xs k b w W 4 ps) && validB (lstP xs k b w W 5 ps)

/-- The cost of loading one record. -/
def costR (xs : List (List Bool)) (k b w W m : Nat) (ps : List Bool) : Nat :=
  6 * (21 * w + 3) + 2 * pB w W ps.length + 2 * (6 * W + 2) + 2 * (W + 1) +
    loadB (fldA xs k b w 0) (fldA xs k b w 1) (fldA xs k b w 2) (fldA xs k b w 3)
      (decC (lstP xs k b w W 4 ps)) (decC (lstP xs k b w W 5 ps)) m

/-- The invariant after r records. -/
def LI (xs : List (List Bool)) (k R T m w W p0 : Nat) (psF : Nat -> List Bool) (x0 : Nat -> List Bool) (r : Nat) (x : Nat -> List Bool) : Prop :=
  (forall r', r' < r -> x r' = winF xs k (bR p0 w r') w W (psF r') /\ Cnt m (x r') (x (Ab T r')) (x (Be T r')) /\
    okR xs k (bR p0 w r') w W (psF r') = true) /\
  (forall r', r <= r' -> r' < T -> x r' = [] /\ x (Ab T r') = [] /\ x (Be T r') = []) /\
  (forall j, j <= 11 -> x (R + j) = []) /\ x (R + 12) = onesL m /\ x (R + 13) = onesL w /\ x (R + 14) = [] /\
  x (R + 15) = [] /\ x (R + 17) = [] /\ x (R + 18) = onesL W /\ binV (x (R + 16)) = bR p0 w r /\
  x (R + 19) = [] /\ x (R + 20) = [] /\ x (R + 21) = [] /\ x (R + 22) = [] /\
  (forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) ->
    (forall r', r' < T -> Nat.beq i r' = false /\ Nat.beq i (Ab T r') = false /\ Nat.beq i (Be T r') = false) ->
    x i = x0 i)

def LoadAll (q : List IIns) (o k R T Nn s : Nat) (psF : Nat -> List Bool) : Prop :=
  forall r, r < T -> RecAtP q (o + (390 + s + s) * r) k R r T (o + (390 + s + s) * (r + 1)) Nn (psF r)

theorem e_bR (p0 w r : Nat) : bR p0 w r + 6 * w = bR p0 w (r + 1) := by
  show p0 + r * (6 * w) + 6 * w = p0 + (r + 1) * (6 * w); lib_nat

/-- One record loader keeps the invariant. -/
theorem load_step (xs : List (List Bool)) (q : List IIns) (o k R T Nn m w W p0 s : Nat) (psF : Nat -> List Bool) (x0 : Nat -> List Bool)
    (he : LoadAll q o k R T Nn s psF) (hR : 3 * T + 1 <= R) (r : Nat) (x : Nat -> List Bool) (hr : r < T)
    (hI : LI xs k R T m w W p0 psF x0 r x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= costR xs k (bR p0 w r) w W m (psF r) + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N (o + (390 + s + s) * r) x (o + (390 + s + s) * (r + 1)) y /\ LI xs k R T m w W p0 psF x0 (r + 1) y) \/
        IRuns xs q N (o + (390 + s + s) * r) x Nn y) := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, J1, J2, J3, J4, I11⟩ := hI
  obtain ⟨x0r, x0A, x0B⟩ := I2 r (Nat.le_refl r) hr
  obtain ⟨N, y, bN, RN, okN, kN⟩ := rec_runP xs q (o + (390 + s + s) * r) k R r T (o + (390 + s + s) * (r + 1)) Nn (psF r) (he r hr) hr hR w W m
    (x (R + 16)) x (I3 0 (Nat.zero_le _)) (I3 1 (Nat.le_of_ble_eq_true rfl)) (I3 2 (Nat.le_of_ble_eq_true rfl))
    (I3 3 (Nat.le_of_ble_eq_true rfl)) (I3 4 (Nat.le_of_ble_eq_true rfl)) (I3 5 (Nat.le_of_ble_eq_true rfl))
    (I3 6 (Nat.le_of_ble_eq_true rfl)) (I3 7 (Nat.le_of_ble_eq_true rfl)) (I3 8 (Nat.le_of_ble_eq_true rfl))
    (I3 9 (Nat.le_of_ble_eq_true rfl)) (I3 10 (Nat.le_of_ble_eq_true rfl)) (I3 11 (Nat.le_refl 11))
    I4 I5 I6 I7 rfl I8 I9 J1 J2 J3 J4 x0r x0A x0B
  rw [I10] at bN RN okN
  refine ⟨N, y, bN, ?_⟩
  have hok : okR xs k (bR p0 w r) w W (psF r) = (validB (lstP xs k (bR p0 w r) w W 4 (psF r)) &&
      validB (lstP xs k (bR p0 w r) w W 5 (psF r))) := rfl
  cases hv : okR xs k (bR p0 w r) w W (psF r) with
  | false =>
    rw [hok] at hv
    rw [hv] at RN
    exact Or.inr RN
  | true =>
    have hv' := hv
    rw [hok] at hv'
    rw [hv'] at RN
    obtain ⟨yr, yc, y12, yp, y13, y18, y14, y15, y17, yw, w19, w20, w21, w22⟩ := okN hv'
    obtain ⟨rR, aR, bRr⟩ := below2 T R r hr hR
    have keep : forall a, a < R -> Nat.beq a r = false -> Nat.beq a (Ab T r) = false -> Nat.beq a (Be T r) = false ->
        y a = x a := fun a h h1 h2 h3 => kN a (fun j _ => below R a j h) h1 h2 h3
    refine Or.inl ⟨RN, ?_, ?_, yw, y12, y13, y14, y15, y17, y18, ?_, w19, w20, w21, w22, ?_⟩
    · intro r' hr'
      cases Nat.lt_or_ge r' r with
      | inl hlt =>
        have hT : r' < T := Nat.lt_trans hlt hr
        obtain ⟨s1, s2, s3⟩ := sep T r r' hr hT (Or.inl hlt)
        obtain ⟨rR', aR', bR'⟩ := below2 T R r' hT hR
        obtain ⟨c1, c2, c3⟩ := I1 r' hlt
        refine ⟨by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_, c3⟩
        rw [keep r' rR' s1.1 s1.2.1 s1.2.2, keep _ aR' s2.1 s2.2.1 s2.2.2, keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c2
      | inr hge =>
        have he' : r' = r := Nat.le_antisymm (Nat.le_of_lt_succ hr') hge
        rw [he']
        exact ⟨yr, yc, hv⟩
    · intro r' h1 h2
      have hlt : r < r' := h1
      obtain ⟨s1, s2, s3⟩ := sep T r r' hr h2 (Or.inr hlt)
      obtain ⟨rR', aR', bR'⟩ := below2 T R r' h2 hR
      obtain ⟨c1, c2, c3⟩ := I2 r' (Nat.le_of_lt hlt) h2
      exact ⟨by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, by rw [keep _ aR' s2.1 s2.2.1 s2.2.2]; exact c2,
        by rw [keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c3⟩
    · rw [yp, e_bR]
    · intro i hi hT
      obtain ⟨t1, t2, t3⟩ := hT r hr
      rw [kN i hi t1 t2 t3]; exact I11 i hi hT

/-- Loading every simulated register of a block. -/
theorem load_all (xs : List (List Bool)) (q : List IIns) (o k R T Nn m w W p0 s : Nat) (psF : Nat -> List Bool) (x0 : Nat -> List Bool)
    (he : LoadAll q o k R T Nn s psF) (hR : 3 * T + 1 <= R) (x : Nat -> List Bool) (h0 : LI xs k R T m w W p0 psF x0 0 x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= sumN (fun r => costR xs k (bR p0 w r) w W m (psF r)) T + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N o x (o + (390 + s + s) * T) y /\ LI xs k R T m w W p0 psF x0 T y) \/ IRuns xs q N o x Nn y) := by
  have t := chain_potX xs q (fun r => o + (390 + s + s) * r) Nn (LI xs k R T m w W p0 psF x0) (fun z => 6 * ones (z (R + 16)))
    (fun r => costR xs k (bR p0 w r) w W m (psF r)) T
    (fun r z hr hz => load_step xs q o k R T Nn m w W p0 s psF x0 he hR r z hr hz) T x (Nat.le_refl T) h0
  exact t

end Found.Pnp1345

#print axioms Found.Pnp1345.e_bR
#print axioms Found.Pnp1345.load_step
#print axioms Found.Pnp1345.load_all

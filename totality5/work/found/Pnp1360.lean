/-
  T330 piece 1360. found/Pnp1360 -- loading every simulated register of a block through the claim
  table (route (a)-2, step (viii), PNP_MAP note 91 progress 53): Pnp1345 for the loader of Pnp1359.
  Each record is four fields of width w, so record r starts at bC p0 w r = p0 + r (4 w); the block
  number stays in J = R + 23 for all records; the claim slot bits of register r and window segment e
  are psCF e r and the value slot bits are psF r. LoadAllC q o D k R T Nn psCF psF places the T
  loaders D instructions apart (the inner labels of each loader are free). The invariant LIC is LI of
  Pnp1345 with the window contents winC and the pass test okRC read through the claim table and
  J = jv kept. load_allC: from LIC 0 the loaders either reach o + D T with LIC T or leave to Nn, with
  cost plus potential at most the sum of recCB over the records plus the potential at the start).

  bC, winC, LIC, LoadAllC; e_bC, load_stepC, load_allC.
    * bC, winC, LIC, LoadAllC; load_allC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1359
import found.Pnp1345

namespace Found.Pnp1360

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA loadB below)
open Found.Pnp1344 (pB)
open Found.Pnp1341 (sep below2)
open Found.Pnp1333 (sumN)
open Found.Pnp1340 (chain_potX)
open Found.Pnp1359 (lstC okRC recCB RecAtC rec_runC)
open Found.Pnp70 (bsel)

/-- The start of record r. -/
def bC (p0 w r : Nat) : Nat := p0 + r * (4 * w)

/-- The window register a record describes, its lists read through the claim table. -/
def winC (xs : List (List Bool)) (k b w W : Nat) (psC0 psC1 ps jv : List Bool) : List Bool :=
  rA (decL (binV (fldA xs k b w 3)) (dropC (binV (fldA xs k b w 2)) (decC (lstC xs k W psC1 ps jv))))
    (rA (decL (binV (fldA xs k b w 1)) (dropC (binV (fldA xs k b w 0)) (decC (lstC xs k W psC0 ps jv)))) [])

/-- The invariant after r records. -/
def LIC (xs : List (List Bool)) (k R T m w W p0 : Nat) (psCF : Nat -> Nat -> List Bool) (psF : Nat -> List Bool)
    (jv : List Bool) (x0 : Nat -> List Bool) (r : Nat) (x : Nat -> List Bool) : Prop :=
  (forall r', r' < r -> x r' = winC xs k (bC p0 w r') w W (psCF 0 r') (psCF 1 r') (psF r') jv /\
    Cnt m (x r') (x (Ab T r')) (x (Be T r')) /\ okRC xs k W (psCF 0 r') (psCF 1 r') (psF r') jv = true) /\
  (forall r', r <= r' -> r' < T -> x r' = [] /\ x (Ab T r') = [] /\ x (Be T r') = []) /\
  (forall j, j <= 11 -> x (R + j) = []) /\ x (R + 12) = onesL m /\ x (R + 13) = onesL w /\ x (R + 14) = [] /\
  x (R + 15) = [] /\ x (R + 17) = [] /\ x (R + 18) = onesL W /\ binV (x (R + 16)) = bC p0 w r /\
  x (R + 19) = [] /\ x (R + 20) = [] /\ x (R + 21) = [] /\ x (R + 22) = [] /\ x (R + 23) = jv /\
  (forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) ->
    (forall r', r' < T -> Nat.beq i r' = false /\ Nat.beq i (Ab T r') = false /\ Nat.beq i (Be T r') = false) ->
    x i = x0 i)

def LoadAllC (q : List IIns) (o D k R T Nn : Nat) (psCF : Nat -> Nat -> List Bool) (psF : Nat -> List Bool) : Prop :=
  forall r, r < T -> Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 => Exists fun a6 =>
    Exists fun a7 => Exists fun a8 => Exists fun a9 => Exists fun a10 => Exists fun a11 => Exists fun a12 =>
    Exists fun a13 => RecAtC q (o + D * r) k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 (o + D * (r + 1)) Nn
      (psCF 0 r) (psCF 1 r) (psF r)

/-- The cost of loading the record at position b through the claim table (recCB without its potential term). -/
def costRC (xs : List (List Bool)) (k b w W m : Nat) (psC0 psC1 ps jv : List Bool) : Nat :=
  4 * (21 * w + 3) + 2 * (7 * jv.length + 2) + (pB jv.length W psC0.length + (W + 1) + pB W W ps.length) +
    (pB jv.length W psC1.length + (W + 1) + pB W W ps.length) + 2 * (6 * W + 2) + 2 * (W + 1) +
    loadB (fldA xs k b w 0) (fldA xs k b w 1) (fldA xs k b w 2) (fldA xs k b w 3)
      (decC (lstC xs k W psC0 ps jv)) (decC (lstC xs k W psC1 ps jv)) m

theorem recCB_eq (xs : List (List Bool)) (k w W m : Nat) (psC0 psC1 ps jv l : List Bool) :
    recCB xs k w W m psC0 psC1 ps jv l = costRC xs k (binV l) w W m psC0 psC1 ps jv + 6 * ones l := rfl

theorem e_bC (p0 w r : Nat) : bC p0 w r + 4 * w = bC p0 w (r + 1) := by
  show p0 + r * (4 * w) + 4 * w = p0 + (r + 1) * (4 * w); lib_nat

theorem r23 (R : Nat) : forall j, j <= 22 -> Nat.beq (R + 23) (R + j) = false := fun _ hj =>
  Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.lt_succ_self 22)) R)

/-- One record loader keeps the invariant. -/
theorem load_stepC (xs : List (List Bool)) (q : List IIns) (o D k R T Nn m w W p0 : Nat)
    (psCF : Nat -> Nat -> List Bool) (psF : Nat -> List Bool) (jv : List Bool) (x0 : Nat -> List Bool)
    (he : LoadAllC q o D k R T Nn psCF psF) (hR : 3 * T + 1 <= R) (r : Nat) (x : Nat -> List Bool) (hr : r < T)
    (hI : LIC xs k R T m w W p0 psCF psF jv x0 r x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= costRC xs k (bC p0 w r) w W m (psCF 0 r) (psCF 1 r) (psF r) jv + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N (o + D * r) x (o + D * (r + 1)) y /\ LIC xs k R T m w W p0 psCF psF jv x0 (r + 1) y) \/
        IRuns xs q N (o + D * r) x Nn y) := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, J1, J2, J3, J4, J5, I11⟩ := hI
  obtain ⟨x0r, x0A, x0B⟩ := I2 r (Nat.le_refl r) hr
  obtain ⟨a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, hrec⟩ := he r hr
  obtain ⟨N, y, bN, RN, okN, kN⟩ := rec_runC xs q (o + D * r) k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    (o + D * (r + 1)) Nn (psCF 0 r) (psCF 1 r) (psF r) hrec hr hR w W m
    (x (R + 16)) jv x (I3 0 (Nat.zero_le _)) (I3 1 (Nat.le_of_ble_eq_true rfl)) (I3 2 (Nat.le_of_ble_eq_true rfl))
    (I3 3 (Nat.le_of_ble_eq_true rfl)) (I3 4 (Nat.le_of_ble_eq_true rfl)) (I3 5 (Nat.le_of_ble_eq_true rfl))
    (I3 6 (Nat.le_of_ble_eq_true rfl)) (I3 7 (Nat.le_of_ble_eq_true rfl)) (I3 8 (Nat.le_of_ble_eq_true rfl))
    (I3 9 (Nat.le_of_ble_eq_true rfl)) (I3 10 (Nat.le_of_ble_eq_true rfl)) (I3 11 (Nat.le_refl 11))
    I4 I5 I6 I7 rfl I8 I9 J1 J2 J3 J4 J5 x0r x0A x0B
  rw [I10] at okN
  rw [recCB_eq, I10] at bN
  refine ⟨N, y, bN, ?_⟩
  cases hv : okRC xs k W (psCF 0 r) (psCF 1 r) (psF r) jv with
  | false =>
    rw [hv] at RN
    exact Or.inr RN
  | true =>
    rw [hv] at RN
    obtain ⟨yr, yc, y12, yp, y13, y18, y14, y15, y17, yw, w19, w20, w21, w22⟩ := okN hv
    obtain ⟨rR, aR, bRr⟩ := below2 T R r hr hR
    have keep : forall a, a < R -> Nat.beq a r = false -> Nat.beq a (Ab T r) = false -> Nat.beq a (Be T r) = false ->
        y a = x a := fun a h h1 h2 h3 => kN a (fun j _ => below R a j h) h1 h2 h3
    have hRr : forall c, Nat.beq (R + c) r = false /\ Nat.beq (R + c) (Ab T r) = false /\ Nat.beq (R + c) (Be T r) = false :=
      fun c => Found.Pnp1326.gtR T r R c hr hR
    refine Or.inl ⟨RN, ?_, ?_, yw, y12, y13, y14, y15, y17, y18, ?_, w19, w20, w21, w22, ?_, ?_⟩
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
        refine ⟨?_, yc, hv⟩
        rw [yr, ← I10]; rfl
    · intro r' h1 h2
      have hlt : r < r' := h1
      obtain ⟨s1, s2, s3⟩ := sep T r r' hr h2 (Or.inr hlt)
      obtain ⟨rR', aR', bR'⟩ := below2 T R r' h2 hR
      obtain ⟨c1, c2, c3⟩ := I2 r' (Nat.le_of_lt hlt) h2
      exact ⟨by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, by rw [keep _ aR' s2.1 s2.2.1 s2.2.2]; exact c2,
        by rw [keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c3⟩
    · rw [yp, e_bC]
    · obtain ⟨t1, t2, t3⟩ := hRr 23
      rw [kN (R + 23) (r23 R) t1 t2 t3]; exact J5
    · intro i hi hT
      obtain ⟨t1, t2, t3⟩ := hT r hr
      rw [kN i hi t1 t2 t3]; exact I11 i hi hT

/-- Loading every simulated register of a block through the claim table. -/
theorem load_allC (xs : List (List Bool)) (q : List IIns) (o D k R T Nn m w W p0 : Nat)
    (psCF : Nat -> Nat -> List Bool) (psF : Nat -> List Bool) (jv : List Bool) (x0 : Nat -> List Bool)
    (he : LoadAllC q o D k R T Nn psCF psF) (hR : 3 * T + 1 <= R) (x : Nat -> List Bool)
    (h0 : LIC xs k R T m w W p0 psCF psF jv x0 0 x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= sumN (fun r => costRC xs k (bC p0 w r) w W m (psCF 0 r) (psCF 1 r) (psF r) jv) T +
        6 * ones (x (R + 16)) /\
      ((IRuns xs q N o x (o + D * T) y /\ LIC xs k R T m w W p0 psCF psF jv x0 T y) \/ IRuns xs q N o x Nn y) := by
  have t := chain_potX xs q (fun r => o + D * r) Nn (LIC xs k R T m w W p0 psCF psF jv x0) (fun z => 6 * ones (z (R + 16)))
    (fun r => costRC xs k (bC p0 w r) w W m (psCF 0 r) (psCF 1 r) (psF r) jv) T
    (fun r z hr hz => load_stepC xs q o D k R T Nn m w W p0 psCF psF jv x0 he hR r z hr hz) T x (Nat.le_refl T) h0
  exact t

end Found.Pnp1360

#print axioms Found.Pnp1360.e_bC
#print axioms Found.Pnp1360.r23
#print axioms Found.Pnp1360.recCB_eq
#print axioms Found.Pnp1360.load_stepC
#print axioms Found.Pnp1360.load_allC

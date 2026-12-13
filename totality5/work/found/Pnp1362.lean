/-
  T330 piece 1362. found/Pnp1362 -- the readout of every simulated register of a block through the
  claim table (route (a)-2, step (viii), PNP_MAP note 91 progress 55): Pnp1351 for the readout gadget
  of Pnp1361. The readout records are two fields of width w, so record r starts at oC p0 w r =
  p0 + r (2 w); register r is read with the claim slot bits psCF r and the value slot bits psF r.
  OutAllC q o D k R T Nn psCF psF places the T gadgets D instructions apart (inner labels free). The
  invariant OIC is OI of Pnp1351 with okOC. out_allC: from OIC 0 the gadgets either reach o + D T with
  OIC T or leave to Nn, with cost plus potential at most the sum of the costs plus the potential at
  the start).

  oC, costOR, OIC, OutAllC; e_oC, out_stepC, out_allC.
    * oC, OIC, OutAllC; out_allC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1361
import found.Pnp1351

namespace Found.Pnp1362

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt)
open Found.Pnp1339 (fldA below)
open Found.Pnp1340 (chain_potX)
open Found.Pnp1333 (sumN)
open Found.Pnp1341 (sep below2)
open Found.Pnp1361 (okOC costOC OutAtC out_runC)

/-- The start of readout record r. -/
def oC (p0 w r : Nat) : Nat := p0 + r * (2 * w)

/-- The cost of readout record r. -/
def costOR (xs : List (List Bool)) (k p0 w W m : Nat) (psCF psF : Nat -> List Bool) (jv : List Bool)
    (c : Nat -> List Bool) (r : Nat) : Nat :=
  costOC w W (psF r).length (psCF r).length jv.length (binV (fldA xs k (oC p0 w r) w 0)) (binV (fldA xs k (oC p0 w r) w 1))
    (c r).length m

/-- The invariant after r readouts. -/
def OIC (xs : List (List Bool)) (k R T m w W p0 : Nat) (psCF psF : Nat -> List Bool) (jv : List Bool)
    (c : Nat -> List Bool) (x0 : Nat -> List Bool) (r : Nat) (x : Nat -> List Bool) : Prop :=
  (forall r', r' < r -> okOC xs k (oC p0 w r') w W (psCF r') (psF r') jv (c r') = true /\ x r' = [] /\
    x (Ab T r') = [] /\ x (Be T r') = []) /\
  (forall r', r <= r' -> r' < T -> x r' = c r' /\ Cnt m (c r') (x (Ab T r')) (x (Be T r'))) /\
  (forall j, j <= 11 -> x (R + j) = []) /\ x (R + 13) = onesL w /\ x (R + 14) = [] /\
  x (R + 15) = [] /\ x (R + 17) = [] /\ x (R + 18) = onesL W /\ binV (x (R + 16)) = oC p0 w r /\
  x (R + 19) = [] /\ x (R + 20) = [] /\ x (R + 21) = [] /\ x (R + 22) = [] /\ x (R + 23) = jv /\
  (forall i, (forall j, j <= 23 -> Nat.beq i (R + j) = false) ->
    (forall r', r' < T -> Nat.beq i r' = false /\ Nat.beq i (Ab T r') = false /\ Nat.beq i (Be T r') = false) ->
    x i = x0 i)

def OutAllC (q : List IIns) (o D k R T Nn : Nat) (psCF psF : Nat -> List Bool) : Prop :=
  forall r, r < T -> Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 =>
    Exists fun a6 => Exists fun a7 => Exists fun a8 => Exists fun a9 => Exists fun a10 => Exists fun a11 =>
    Exists fun a12 => Exists fun a13 => Exists fun a14 =>
    OutAtC q (o + D * r) k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (o + D * (r + 1)) Nn (psCF r) (psF r)

theorem e_oC (p0 w r : Nat) : oC p0 w r + 2 * w = oC p0 w (r + 1) := by
  show p0 + r * (2 * w) + 2 * w = p0 + (r + 1) * (2 * w); lib_nat

/-- One readout keeps the invariant. -/
theorem out_stepC (xs : List (List Bool)) (q : List IIns) (o D k R T Nn m w W p0 : Nat) (psCF psF : Nat -> List Bool)
    (jv : List Bool) (c : Nat -> List Bool) (x0 : Nat -> List Bool)
    (he : OutAllC q o D k R T Nn psCF psF) (hR : 3 * T + 1 <= R) (r : Nat) (x : Nat -> List Bool) (hr : r < T)
    (hI : OIC xs k R T m w W p0 psCF psF jv c x0 r x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= costOR xs k p0 w W m psCF psF jv c r + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N (o + D * r) x (o + D * (r + 1)) y /\
          OIC xs k R T m w W p0 psCF psF jv c x0 (r + 1) y) \/
        IRuns xs q N (o + D * r) x Nn y) := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, J1, J2, J3, J4, J5, I11⟩ := hI
  obtain ⟨x0r, x0c⟩ := I2 r (Nat.le_refl r) hr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hout⟩ := he r hr
  obtain ⟨N, y, bN, RN, okN⟩ := out_runC xs q (o + D * r) k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    (o + D * (r + 1)) Nn (psCF r) (psF r) hout hr hR w W m (x (R + 16)) jv (c r) x
    (I3 0 (Nat.zero_le _)) (I3 1 (Nat.le_of_ble_eq_true rfl)) (I3 2 (Nat.le_of_ble_eq_true rfl))
    (I3 3 (Nat.le_of_ble_eq_true rfl)) (I3 4 (Nat.le_of_ble_eq_true rfl)) (I3 5 (Nat.le_of_ble_eq_true rfl))
    (I3 6 (Nat.le_of_ble_eq_true rfl)) (I3 7 (Nat.le_of_ble_eq_true rfl)) (I3 8 (Nat.le_of_ble_eq_true rfl))
    (I3 9 (Nat.le_of_ble_eq_true rfl)) (I3 10 (Nat.le_of_ble_eq_true rfl)) (I3 11 (Nat.le_refl 11))
    I4 I5 I6 rfl I7 I8 J1 J2 J3 J4 J5 x0r x0c
  rw [I9] at bN RN okN
  refine ⟨N, y, bN, ?_⟩
  cases hv : okOC xs k (oC p0 w r) w W (psCF r) (psF r) jv (c r) with
  | false =>
    rw [hv] at RN
    exact Or.inr RN
  | true =>
    rw [hv] at RN
    obtain ⟨y11, yr, ya, yb, yp, y13, y18, y14, y15, y17, w19, w20, w21, w22, w23, kN⟩ := okN hv
    have keep : forall a, a < R -> Nat.beq a r = false -> Nat.beq a (Ab T r) = false -> Nat.beq a (Be T r) = false ->
        y a = x a := fun a h h1 h2 h3 => kN a (fun j _ => below R a j h) h1 h2 h3
    refine Or.inl ⟨RN, ?_, ?_, y11, y13, y14, y15, y17, y18, ?_, w19, w20, w21, w22, w23, ?_⟩
    · intro r' hr'
      cases Nat.lt_or_ge r' r with
      | inl hlt =>
        have hT : r' < T := Nat.lt_trans hlt hr
        obtain ⟨s1, s2, s3⟩ := sep T r r' hr hT (Or.inl hlt)
        obtain ⟨rR', aR', bR'⟩ := below2 T R r' hT hR
        obtain ⟨c0, c1, c2, c3⟩ := I1 r' hlt
        refine ⟨c0, by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_, ?_⟩
        · rw [keep _ aR' s2.1 s2.2.1 s2.2.2]; exact c2
        · rw [keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c3
      | inr hge =>
        have he' : r' = r := Nat.le_antisymm (Nat.le_of_lt_succ hr') hge
        rw [he']
        exact ⟨hv, yr, ya, yb⟩
    · intro r' h1 h2
      have hlt : r < r' := h1
      obtain ⟨s1, s2, s3⟩ := sep T r r' hr h2 (Or.inr hlt)
      obtain ⟨rR', aR', bR'⟩ := below2 T R r' h2 hR
      obtain ⟨c1, c2⟩ := I2 r' (Nat.le_of_lt hlt) h2
      refine ⟨by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_⟩
      rw [keep _ aR' s2.1 s2.2.1 s2.2.2, keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c2
    · rw [yp, e_oC]
    · intro i hi hT
      obtain ⟨t1, t2, t3⟩ := hT r hr
      rw [kN i hi t1 t2 t3]; exact I11 i hi hT

/-- The readout of every simulated register of a block. -/
theorem out_allC (xs : List (List Bool)) (q : List IIns) (o D k R T Nn m w W p0 : Nat) (psCF psF : Nat -> List Bool)
    (jv : List Bool) (c : Nat -> List Bool) (x0 : Nat -> List Bool)
    (he : OutAllC q o D k R T Nn psCF psF) (hR : 3 * T + 1 <= R) (x : Nat -> List Bool)
    (h0 : OIC xs k R T m w W p0 psCF psF jv c x0 0 x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= sumN (costOR xs k p0 w W m psCF psF jv c) T + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N o x (o + D * T) y /\ OIC xs k R T m w W p0 psCF psF jv c x0 T y) \/
        IRuns xs q N o x Nn y) := by
  have t := chain_potX xs q (fun r => o + D * r) Nn (OIC xs k R T m w W p0 psCF psF jv c x0)
    (fun z => 6 * ones (z (R + 16))) (costOR xs k p0 w W m psCF psF jv c) T
    (fun r z hr hz => out_stepC xs q o D k R T Nn m w W p0 psCF psF jv c x0 he hR r z hr hz) T x (Nat.le_refl T) h0
  exact t

end Found.Pnp1362

#print axioms Found.Pnp1362.e_oC
#print axioms Found.Pnp1362.out_stepC
#print axioms Found.Pnp1362.out_allC

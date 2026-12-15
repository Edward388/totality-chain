/-
  T330 piece 1530. found/Pnp1530 -- the strict readout of every simulated register of the goal block
  (route (a)-2, PNP_MAP note 91 progress 162): OutAllCS is OutAllC of Pnp1362 with the strict readout
  gadget OutAtCS of Pnp1500 (strict compare, okOS of Pnp1498) in place of OutAtC. The invariant OICS
  is OIC with okOS. out_allCS: from OICS 0 the gadgets either reach o + D T with OICS T (every
  register of the goal block read out strictly) or leave to Nn, with the same cost bound as out_allC.

  OICS, OutAllCS; out_stepCS, out_allCS.
    * OICS, OutAllCS; out_allCS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1362
import found.Pnp1500

namespace Found.Pnp1530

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
open Found.Pnp1361 (costOC)
open Found.Pnp1498 (okOS)
open Found.Pnp1500 (OutAtCS out_runCS)
open Found.Pnp1362 (oC costOR e_oC)

/-- The invariant after r readouts. -/
def OICS (xs : List (List Bool)) (k R T m w W p0 : Nat) (psCF psF : Nat -> List Bool) (jv : List Bool)
    (c : Nat -> List Bool) (x0 : Nat -> List Bool) (r : Nat) (x : Nat -> List Bool) : Prop :=
  (forall r', r' < r -> okOS xs k (oC p0 w r') w W (psCF r') (psF r') jv (c r') = true /\ x r' = [] /\
    x (Ab T r') = [] /\ x (Be T r') = []) /\
  (forall r', r <= r' -> r' < T -> x r' = c r' /\ Cnt m (c r') (x (Ab T r')) (x (Be T r'))) /\
  (forall j, j <= 11 -> x (R + j) = []) /\ x (R + 13) = onesL w /\ x (R + 14) = [] /\
  x (R + 15) = [] /\ x (R + 17) = [] /\ x (R + 18) = onesL W /\ binV (x (R + 16)) = oC p0 w r /\
  x (R + 19) = [] /\ x (R + 20) = [] /\ x (R + 21) = [] /\ x (R + 22) = [] /\ x (R + 23) = jv /\
  (forall i, (forall j, j <= 23 -> Nat.beq i (R + j) = false) ->
    (forall r', r' < T -> Nat.beq i r' = false /\ Nat.beq i (Ab T r') = false /\ Nat.beq i (Be T r') = false) ->
    x i = x0 i)

def OutAllCS (q : List IIns) (o D k R T Nn : Nat) (psCF psF : Nat -> List Bool) : Prop :=
  forall r, r < T -> Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 =>
    Exists fun a6 => Exists fun a7 => Exists fun a8 => Exists fun a9 => Exists fun a10 => Exists fun a11 =>
    Exists fun a12 => Exists fun a13 => Exists fun a14 =>
    OutAtCS q (o + D * r) k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (o + D * (r + 1)) Nn (psCF r) (psF r)

/-- One readout keeps the invariant. -/
theorem out_stepCS (xs : List (List Bool)) (q : List IIns) (o D k R T Nn m w W p0 : Nat) (psCF psF : Nat -> List Bool)
    (jv : List Bool) (c : Nat -> List Bool) (x0 : Nat -> List Bool)
    (he : OutAllCS q o D k R T Nn psCF psF) (hR : 3 * T + 1 <= R) (r : Nat) (x : Nat -> List Bool) (hr : r < T)
    (hI : OICS xs k R T m w W p0 psCF psF jv c x0 r x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= costOR xs k p0 w W m psCF psF jv c r + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N (o + D * r) x (o + D * (r + 1)) y /\
          OICS xs k R T m w W p0 psCF psF jv c x0 (r + 1) y) \/
        IRuns xs q N (o + D * r) x Nn y) := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, J1, J2, J3, J4, J5, I11⟩ := hI
  obtain ⟨x0r, x0c⟩ := I2 r (Nat.le_refl r) hr
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hout⟩ := he r hr
  obtain ⟨N, y, bN, RN, okN⟩ := out_runCS xs q (o + D * r) k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    (o + D * (r + 1)) Nn (psCF r) (psF r) hout hr hR w W m (x (R + 16)) jv (c r) x
    (I3 0 (Nat.zero_le _)) (I3 1 (Nat.le_of_ble_eq_true rfl)) (I3 2 (Nat.le_of_ble_eq_true rfl))
    (I3 3 (Nat.le_of_ble_eq_true rfl)) (I3 4 (Nat.le_of_ble_eq_true rfl)) (I3 5 (Nat.le_of_ble_eq_true rfl))
    (I3 6 (Nat.le_of_ble_eq_true rfl)) (I3 7 (Nat.le_of_ble_eq_true rfl)) (I3 8 (Nat.le_of_ble_eq_true rfl))
    (I3 9 (Nat.le_of_ble_eq_true rfl)) (I3 10 (Nat.le_of_ble_eq_true rfl)) (I3 11 (Nat.le_refl 11))
    I4 I5 I6 rfl I7 I8 J1 J2 J3 J4 J5 x0r x0c
  rw [I9] at bN RN okN
  refine ⟨N, y, bN, ?_⟩
  cases hv : okOS xs k (oC p0 w r) w W (psCF r) (psF r) jv (c r) with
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
theorem out_allCS (xs : List (List Bool)) (q : List IIns) (o D k R T Nn m w W p0 : Nat) (psCF psF : Nat -> List Bool)
    (jv : List Bool) (c : Nat -> List Bool) (x0 : Nat -> List Bool)
    (he : OutAllCS q o D k R T Nn psCF psF) (hR : 3 * T + 1 <= R) (x : Nat -> List Bool)
    (h0 : OICS xs k R T m w W p0 psCF psF jv c x0 0 x) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= sumN (costOR xs k p0 w W m psCF psF jv c) T + 6 * ones (x (R + 16)) /\
      ((IRuns xs q N o x (o + D * T) y /\ OICS xs k R T m w W p0 psCF psF jv c x0 T y) \/
        IRuns xs q N o x Nn y) := by
  have t := chain_potX xs q (fun r => o + D * r) Nn (OICS xs k R T m w W p0 psCF psF jv c x0)
    (fun z => 6 * ones (z (R + 16))) (costOR xs k p0 w W m psCF psF jv c) T
    (fun r z hr hz => out_stepCS xs q o D k R T Nn m w W p0 psCF psF jv c x0 he hR r z hr hz) T x (Nat.le_refl T) h0
  exact t

end Found.Pnp1530

#print axioms Found.Pnp1530.out_stepCS
#print axioms Found.Pnp1530.out_allCS

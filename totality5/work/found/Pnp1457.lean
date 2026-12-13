/-
  T330 piece 1457. found/Pnp1457 -- the cover check of all claims of an item (route (a)-2,
  PNP_MAP note 91 progress 99, (C1)): m copies of ClmCovAt of Pnp1456 one after another, copy d
  from D d to D (d + 1) with slot bits ps d and inner labels L d 0 .. L d 29. cov_all: from the
  resting states the run rejects, or reaches D m and then every claim d < m passes cov1; the areas
  are back in their resting states and every other register is kept.

  R6St, CovAllAt, cov_all.
    * R6St, CovAllAt; cov_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1456

namespace Found.Pnp1457

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1455 (CSt)
open Found.Pnp1456 (memL cov1 ClmCovAt clm_cov)

/-- The resting state of the pointer area. -/
structure R6St (R6 Wc : Nat) (x : Nat -> List Bool) : Prop where
  g1 : x (R6 + 1) = []
  g2 : x (R6 + 2) = []
  g3 : x (R6 + 3) = []
  g4 : x (R6 + 4) = []
  z5 : x (R6 + 5) = []
  z6 : x (R6 + 6) = []
  z7 : x (R6 + 7) = []
  s8 : x (R6 + 8) = onesL Wc

def CovAllAt (q : List IIns) (k R R4 R5 R6 PJs nJs Qs Cnt Nn : Nat) (D : Nat -> Nat) (ps : Nat -> List Bool)
    (L : Nat -> Nat -> Nat) (m : Nat) : Prop :=
  forall d, d < m -> ClmCovAt q (D d) k R R4 R5 R6 PJs nJs Qs Cnt (D (d + 1)) Nn (ps d) (L d 0) (L d 1) (L d 2) (L d 3)
    (L d 4) (L d 5) (L d 6) (L d 7) (L d 8) (L d 9) (L d 10) (L d 11) (L d 12) (L d 13) (L d 14) (L d 15) (L d 16)
    (L d 17) (L d 18) (L d 19) (L d 20) (L d 21) (L d 22) (L d 23) (L d 24) (L d 25) (L d 26) (L d 27) (L d 28) (L d 29)

theorem cov_all (xs : List (List Bool)) (q : List IIns) (k R R4 R5 R6 PJs nJs Qs Cnt Nn : Nat) (D : Nat -> Nat)
    (ps : Nat -> List Bool) (L : Nat -> Nat -> Nat)
    (h4 : R + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (hPJ : PJs < R) (hnJ : nJs < R) (hQ : Qs < R) (hC : Cnt < R)
    (W rI Wc nJ cnt : Nat) (jv pj qs : List Bool) :
    forall (m : Nat) (x : Nat -> List Bool), CovAllAt q k R R4 R5 R6 PJs nJs Qs Cnt Nn D ps L m ->
    CSt R4 W 0 x -> CSt R5 W rI x -> R6St R6 Wc x ->
    x (R + 23) = jv -> x PJs = pj -> x nJs = onesL nJ -> x Qs = qs -> x Cnt = onesL cnt ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N (D 0) x (D m) y /\
        (forall d, d < m -> cov1 (rdL xs k (binV (rA (ps d) jv)) Wc []) (memL xs k (binV pj) W 0 nJ)
          (memL xs k (binV qs) W rI cnt)) /\
        CSt R4 W 0 y /\ CSt R5 W rI y /\ R6St R6 Wc y /\ forall i, (i < R4 \/ R6 + 92 <= i) -> y i = x i) \/
      IRuns xs q N (D 0) x Nn y
  | 0, x, _, s4, s5, s6, _, _, _, _, _ =>
    ⟨0, x, Or.inl ⟨⟨rfl, fun _ => rfl⟩, fun d hd => absurd hd (Nat.not_lt_zero d), s4, s5, s6, fun _ _ => rfl⟩⟩
  | m + 1, x, he, s4, s5, s6, x23, xPJ, xnJ, xQ, xC => by
    have l4 : forall z, z < R -> z < R4 := fun z hz => Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_add_right R 92) h4)
    obtain ⟨N1, y1, r1⟩ := cov_all xs q k R R4 R5 R6 PJs nJs Qs Cnt Nn D ps L h4 h5 h6 hPJ hnJ hQ hC W rI Wc nJ cnt jv pj qs
      m x (fun d hd => he d (Nat.lt_succ_of_lt hd)) s4 s5 s6 x23 xPJ xnJ xQ xC
    cases r1 with
    | inr F => exact ⟨N1, y1, Or.inr F⟩
    | inl A =>
      obtain ⟨R1, cv, c4, c5, c6, fr⟩ := A
      have kp : forall z, z < R -> y1 z = x z := fun z hz => fr z (Or.inl (l4 z hz))
      have k23 : y1 (R + 23) = jv := (fr _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
        (Nat.le_of_ble_eq_true rfl : 23 < 92) R) h4))).trans x23
      obtain ⟨N2, y2, r2⟩ := clm_cov xs q (D m) k R R4 R5 R6 PJs nJs Qs Cnt (D (m + 1)) Nn (ps m) (L m 0) (L m 1) (L m 2)
        (L m 3) (L m 4) (L m 5) (L m 6) (L m 7) (L m 8) (L m 9) (L m 10) (L m 11) (L m 12) (L m 13) (L m 14) (L m 15)
        (L m 16) (L m 17) (L m 18) (L m 19) (L m 20) (L m 21) (L m 22) (L m 23) (L m 24) (L m 25) (L m 26) (L m 27)
        (L m 28) (L m 29) (he m (Nat.lt_succ_self m)) h4 h5 h6 hPJ hnJ hQ hC W rI Wc nJ cnt jv pj qs y1 c4 c5
        c6.g1 c6.g2 c6.g3 c6.g4 c6.z5 c6.z6 c6.z7 c6.s8 k23 ((kp _ hPJ).trans xPJ) ((kp _ hnJ).trans xnJ)
        ((kp _ hQ).trans xQ) ((kp _ hC).trans xC)
      cases r2 with
      | inr F => exact ⟨_, y2, Or.inr (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 F)⟩
      | inl B =>
        obtain ⟨R2, cv2, d4, d5, e1, e2, e3, e4, e5, e6, e7, e8, fr2⟩ := B
        refine ⟨_, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, fun d hd => ?_, d4, d5,
          ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩, fun i hi => (fr2 i hi).trans (fr i hi)⟩⟩
        cases Nat.lt_or_ge d m with
        | inl h => exact cv d h
        | inr h =>
          have hdm : d = m := Nat.le_antisymm (Nat.le_of_lt_succ hd) h
          rw [hdm]; exact cv2

end Found.Pnp1457

#print axioms Found.Pnp1457.cov_all

/-
  T330 piece 1646. found/Pnp1646 -- the cover check of one entry as a decision (route (a)-2, PNP_MAP
  note 91 progress 288, completeness step D9d): CWhy is the reject reason of the cover check of one
  entry jv: the predecessor reason of pred_covD (Pnp1643) or the claim reason of cov_allD (Pnp1645).
  item_covD is item_cov (Pnp1461) with these two, so its reject branch also says CWhy.

  CWhy, item_covD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1461
import found.Pnp1460
import found.Pnp1643
import found.Pnp1645

namespace Found.Pnp1646

set_option autoImplicit false

open Found.Pnp1461 (ItemCovAt)

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1455 (CSt)
open Found.Pnp1456 (memL cov1)
open Found.Pnp1457 (R6St CovAllAt cov_all)
open Found.Pnp1460 (succL PredAt pred_cov)


/-- The reject reason of the cover check of one entry jv. -/
def CWhy (xs : List (List Bool)) (k W rI Wc nJ cnt m : Nat) (pj qs : List Bool) (ps : Nat -> List Bool) (jv : List Bool) : Prop :=
  (Found.Pnp1354.allF jv = false /\
    (forall i, i < nJ -> Found.Pnp1371.incB (Found.Pnp1454.ent xs k (binV pj) W 0 i) jv = false) /\
    (forall i, i < cnt -> Found.Pnp1371.incB (Found.Pnp1454.ent xs k (binV qs) W rI i) jv = false)) \/
  Exists fun d => d < m /\ (rdL xs k (binV (rA (ps d) jv)) Wc [] = [] \/ Exists fun u => rdL xs k (binV (rA (ps d) jv)) Wc [] = true :: u /\
    Not (memL xs k (binV pj) W 0 nJ u) /\ Not (memL xs k (binV qs) W rI cnt u))

theorem item_covD (xs : List (List Bool)) (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt Nn : Nat) (D : Nat -> Nat)
    (ps : Nat -> List Bool) (L : Nat -> Nat -> Nat) (m : Nat) (A : Nat -> Nat)
    (he : ItemCovAt q o k R R4 R5 R6 PJs nJs Qs Cnt Nn D ps L m A)
    (h4 : R + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (hPJ : PJs < R) (hnJ : nJs < R) (hQ : Qs < R) (hC : Cnt < R)
    (W rI Wc nJ cnt : Nat) (jv pj qs : List Bool) (x : Nat -> List Bool)
    (s4 : CSt R4 W 0 x) (s5 : CSt R5 W rI x) (s6 : R6St R6 Wc x)
    (x23 : x (R + 23) = jv) (xPJ : x PJs = pj) (xnJ : x nJs = onesL nJ) (xQ : x Qs = qs) (xC : x Cnt = onesL cnt) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (D m) y /\
        (binV jv = 0 \/ succL xs k (binV pj) W 0 nJ jv \/ succL xs k (binV qs) W rI cnt jv) /\
        (forall d, d < m -> cov1 (rdL xs k (binV (rA (ps d) jv)) Wc []) (memL xs k (binV pj) W 0 nJ)
          (memL xs k (binV qs) W rI cnt)) /\
        CSt R4 W 0 y /\ CSt R5 W rI y /\ R6St R6 Wc y /\ forall i, (i < R4 \/ R6 + 92 <= i) -> y i = x i) \/
      (IRuns xs q N o x Nn y /\ CWhy xs k W rI Wc nJ cnt m pj qs ps jv) := by
  have l4 : forall z, z < R -> z < R4 := fun z hz => Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_add_right R 92) h4)
  obtain ⟨N1, y1, r1⟩ := Found.Pnp1643.pred_covD xs q o k R R4 R5 R6 PJs nJs Qs Cnt (D 0) Nn (A 0) (A 1) (A 2) (A 3) (A 4) (A 5) (A 6)
    (A 7) (A 8) (A 9) (A 10) (A 11) (A 12) (A 13) (A 14) (A 15) (A 16) (A 17) (A 18) (A 19) (A 20) (A 21) (A 22) (A 23)
    (A 24) (A 25) (A 26) (A 27) (A 28) (A 29) (A 30) (A 31) (A 32) (A 33) he.pr h4 h5 h6 hPJ hnJ hQ hC W rI Wc nJ cnt
    jv pj qs x s4 s5 s6 x23 xPJ xnJ xQ xC
  cases r1 with
  | inr F => exact ⟨N1, y1, Or.inr ⟨F.1, Or.inl F.2⟩⟩
  | inl A1 =>
    obtain ⟨R1, pc, c4, c5, c6, fr⟩ := A1
    have kp : forall z, z < R -> y1 z = x z := fun z hz => fr z (Or.inl (l4 z hz))
    have k23 : y1 (R + 23) = jv := (fr _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
      (Nat.le_of_ble_eq_true rfl : 23 < 92) R) h4))).trans x23
    obtain ⟨N2, y2, r2⟩ := Found.Pnp1645.cov_allD xs q k R R4 R5 R6 PJs nJs Qs Cnt Nn D ps L h4 h5 h6 hPJ hnJ hQ hC W rI Wc nJ cnt jv pj qs
      m y1 he.cv c4 c5 c6 k23 ((kp _ hPJ).trans xPJ) ((kp _ hnJ).trans xnJ) ((kp _ hQ).trans xQ) ((kp _ hC).trans xC)
    cases r2 with
    | inr F => exact ⟨_, y2, Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 F.1, Or.inr F.2⟩⟩
    | inl B =>
      obtain ⟨R2, cv, d4, d5, d6, fr2⟩ := B
      exact ⟨_, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, pc, cv, d4, d5, d6,
        fun i hi => (fr2 i hi).trans (fr i hi)⟩⟩

end Found.Pnp1646

#print axioms Found.Pnp1646.item_covD

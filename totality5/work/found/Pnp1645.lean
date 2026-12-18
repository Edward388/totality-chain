/-
  T330 piece 1645. found/Pnp1645 -- all cover claims of one item as a decision (route (a)-2, PNP_MAP
  note 91 progress 287, completeness step D9c): cov_allD is cov_all (Pnp1457) with clm_covD (Pnp1644),
  so its reject branch also says why: for some pointer d < m the claim is empty, or it is a set claim
  whose node is neither in the J list nor among the earlier cover entries.

  cov_allD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1457
import found.Pnp1456
import found.Pnp1644

namespace Found.Pnp1645

set_option autoImplicit false

open Found.Pnp1457 (R6St CovAllAt)

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1455 (CSt)
open Found.Pnp1456 (memL cov1 ClmCovAt clm_cov)



theorem cov_allD (xs : List (List Bool)) (q : List IIns) (k R R4 R5 R6 PJs nJs Qs Cnt Nn : Nat) (D : Nat -> Nat)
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
      (IRuns xs q N (D 0) x Nn y /\ Exists fun d => d < m /\ (rdL xs k (binV (rA (ps d) jv)) Wc [] = [] \/ Exists fun u => rdL xs k (binV (rA (ps d) jv)) Wc [] = true :: u /\
        Not (memL xs k (binV pj) W 0 nJ u) /\ Not (memL xs k (binV qs) W rI cnt u)))
  | 0, x, _, s4, s5, s6, _, _, _, _, _ =>
    ⟨0, x, Or.inl ⟨⟨rfl, fun _ => rfl⟩, fun d hd => absurd hd (Nat.not_lt_zero d), s4, s5, s6, fun _ _ => rfl⟩⟩
  | m + 1, x, he, s4, s5, s6, x23, xPJ, xnJ, xQ, xC => by
    have l4 : forall z, z < R -> z < R4 := fun z hz => Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_add_right R 92) h4)
    obtain ⟨N1, y1, r1⟩ := cov_allD xs q k R R4 R5 R6 PJs nJs Qs Cnt Nn D ps L h4 h5 h6 hPJ hnJ hQ hC W rI Wc nJ cnt jv pj qs
      m x (fun d hd => he d (Nat.lt_succ_of_lt hd)) s4 s5 s6 x23 xPJ xnJ xQ xC
    cases r1 with
    | inr F =>
      obtain ⟨FR, d, hd, w⟩ := F
      exact ⟨N1, y1, Or.inr ⟨FR, d, Nat.lt_succ_of_lt hd, w⟩⟩
    | inl A =>
      obtain ⟨R1, cv, c4, c5, c6, fr⟩ := A
      have kp : forall z, z < R -> y1 z = x z := fun z hz => fr z (Or.inl (l4 z hz))
      have k23 : y1 (R + 23) = jv := (fr _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
        (Nat.le_of_ble_eq_true rfl : 23 < 92) R) h4))).trans x23
      obtain ⟨N2, y2, r2⟩ := Found.Pnp1644.clm_covD xs q (D m) k R R4 R5 R6 PJs nJs Qs Cnt (D (m + 1)) Nn (ps m) (L m 0) (L m 1) (L m 2)
        (L m 3) (L m 4) (L m 5) (L m 6) (L m 7) (L m 8) (L m 9) (L m 10) (L m 11) (L m 12) (L m 13) (L m 14) (L m 15)
        (L m 16) (L m 17) (L m 18) (L m 19) (L m 20) (L m 21) (L m 22) (L m 23) (L m 24) (L m 25) (L m 26) (L m 27)
        (L m 28) (L m 29) (he m (Nat.lt_succ_self m)) h4 h5 h6 hPJ hnJ hQ hC W rI Wc nJ cnt jv pj qs y1 c4 c5
        c6.g1 c6.g2 c6.g3 c6.g4 c6.z5 c6.z6 c6.z7 c6.s8 k23 ((kp _ hPJ).trans xPJ) ((kp _ hnJ).trans xnJ)
        ((kp _ hQ).trans xQ) ((kp _ hC).trans xC)
      cases r2 with
      | inr F => exact ⟨_, y2, Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 F.1, m, Nat.lt_succ_self m, F.2⟩⟩
      | inl B =>
        obtain ⟨R2, cv2, d4, d5, e1, e2, e3, e4, e5, e6, e7, e8, fr2⟩ := B
        refine ⟨_, y2, Or.inl ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, fun d hd => ?_, d4, d5,
          ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩, fun i hi => (fr2 i hi).trans (fr i hi)⟩⟩
        cases Nat.lt_or_ge d m with
        | inl h => exact cv d h
        | inr h =>
          have hdm : d = m := Nat.le_antisymm (Nat.le_of_lt_succ hd) h
          rw [hdm]; exact cv2

end Found.Pnp1645

#print axioms Found.Pnp1645.cov_allD

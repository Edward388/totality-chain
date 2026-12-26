/-
  lib/acc/AccUnitW66S.lean — T46 shared library, P vs NP cell 5' (round 1312, unit bound with padded windows).
  unit_familyS, w66_unitsS: AccUnitFam.unit_family and AccUnitW66.w66_units where the placement pos need only land
  below n on block slots (bk j (dv S i) (md S i) != 0), through AccUnitPad.unit_of_blocksS. Padding slots may point
  past n, so blocks of different sizes (at most S) can fill windows of the common size S.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitPad
import lib.acc.AccUnitW66
namespace LibAccUnitW66S
open LibMod (md dv)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (csum NotInL Nodup LtL)
open LibAccUnitCirc (Neut DL)
open LibAccUnitMk (Inj)
open LibAccUnitBlk (nthW)
open LibAccIndepGreedy (rd cnt AllP FanL sumDeg)
open LibAccUnitPick (zlB ups)
open LibAccUnitDeg (FanU unit_count)
open LibAccUnitWire (catU cnt_pos sumDegU_le)
open LibAccUnitFam (AllL dl_of fin_choice blk_lt blk_ne blk_ne2 add_cancel)
open LibAccUnitW66 (fanU_of nodup_catU)

/-- unit_family with positions below n required only on block slots. -/
theorem unit_familyS (n : Nat) (L : List (List Nat × Nat)) (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m))
    (bk : Nat → Nat → Nat → Nat) (hb : ∀ j C p, bk j C p ≤ 1)
    (h2 : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk j C p * wAt (nthW L t) (pos (S * (2 * L.length + 1) * j + (S * C + p)))) S) = 0)
    (hodd : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (sumN (bk j C) S) = 1)
    (hn : ∀ j i, j < m → i < S * (2 * L.length + 1) → bk j (dv S i) (md S i) ≠ 0 →
      pos (S * (2 * L.length + 1) * j + i) < n) :
    ∃ U : Nat → LibAccUnitCirc.Unit,
      (∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ Neut (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1) ∧
      (∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1) := by
  generalize hN : S * (2 * L.length + 1) = N at hinj h2 hn
  let Q : Nat → LibAccUnitCirc.Unit → Prop := fun j u =>
    (Nodup u.1 ∧ LtL n u.1 ∧ Neut u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) ∧
    (∀ e, (∀ i, i < N → pos (N * j + i) ≠ e) → NotInL e u.1) ∧
    (∀ P : Nat → Prop, (∀ i, i < N → bk j (dv S i) (md S i) ≠ 0 → P (pos (N * j + i))) → AllL P u.1)
  have hex : ∀ j, j < m → ∃ u, Q j u := fun j hj => by
    have hij : Inj (fun i => pos (N * j + i)) (S * (2 * L.length + 1)) := by
      rw [hN]
      intro i i' hi hi' e
      have := hinj _ _ (blk_lt N j i m hj hi) (blk_lt N j i' m hj hi') e
      exact add_cancel _ _ _ this
    obtain ⟨u, a, b, c, d, e, f⟩ := LibAccUnitPad.unit_of_blocksS n L S (fun i => pos (N * j + i)) hij (bk j) (hb j)
      (fun C t hC ht => h2 j C t hj hC ht) (fun C hC => hodd j C hj hC) (fun i hi hb0 => hn j i hj (by rw [← hN]; exact hi) hb0)
    exact ⟨u, ⟨a, b, c, d⟩, fun q hq => e q (by rw [hN]; exact hq), fun P hP => f P (by rw [hN]; exact hP)⟩
  obtain ⟨U, hU⟩ := fin_choice Q m hex
  refine ⟨U, fun j hj => (hU j hj).1, fun p q hp hq hpq => ?_⟩
  refine dl_of (U q).1 (fun e => ∀ i, i < N → pos (N * q + i) ≠ e) (hU q hq).2.1 (U p).1 ?_
  refine (hU p hp).2.2 _ (fun i hi _ i' hi' e => ?_)
  have := hinj _ _ (blk_lt N q i' m hq hi') (blk_lt N p i m hp hi) e
  exact blk_ne2 N q p i' i hi' hi (fun z => hpq z.symm) this


/-- w66_units with positions below n required only on block slots. -/
theorem w66_unitsS (n : Nat) (L G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW L x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m))
    (bk : Nat → Nat → Nat → Nat) (hb : ∀ j C p, bk j C p ≤ 1)
    (h2 : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk j C p * wAt (nthW L t) (pos (S * (2 * L.length + 1) * j + (S * C + p)))) S) = 0)
    (hodd : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (sumN (bk j C) S) = 1)
    (hn : ∀ j i, j < m → i < S * (2 * L.length + 1) → bk j (dv S i) (md S i) ≠ 0 →
      pos (S * (2 * L.length + 1) * j + i) < n) :
    ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  obtain ⟨U, hu, hdis⟩ := unit_familyS n L S m pos hinj bk hb h2 hodd hn
  have hnd := nodup_catU U m (fun j hj => (hu j hj).1) hdis m (Nat.le_refl m)
  refine ⟨catU U (ups m), hnd, LibAccUnitW66.w66_units.lt_catU n U m (fun j hj => (hu j hj).2.1) m (Nat.le_refl m), fun t => ?_⟩
  exact Nat.le_trans (unit_count n L G psi hc x hx U m D t hu hdis (fanU_of D U _ G (hfan _ hnd)))
    (Nat.add_le_add_right (sumDegU_le G U (ups m)) _)

end LibAccUnitW66S

#print axioms LibAccUnitW66S.unit_familyS
#print axioms LibAccUnitW66S.w66_unitsS

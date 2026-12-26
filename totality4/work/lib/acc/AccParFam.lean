/-
  lib/acc/AccParFam.lean — T46 shared library, P vs NP cell 5' (round 1324, families of parity-tracking units).
  odd_unitSD, unit_of_blocksSD, unit_familySD, w66_unitsSD: AccUnitPad.odd_unitS, unit_of_blocksS and
  AccUnitW66S.unit_familyS, w66_unitsS for large gates with tracking bits (AccParCirc.GD): blocks whose mod-2 weight
  sum at each large gate is its tracking bit d give parity-tracking units (AccParCirc.NeutD), and m (2k+1) windows of
  such blocks give m (t + 1) <= sumDeg G ps + 11 (t D + 2)(t + 1) (via AccParCount.unit_countD).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccParCount
import lib.acc.AccUnitBlkD
import lib.acc.AccUnitW66S
namespace LibAccParFam
open LibMod (md dv md_lt md_mul_r)
open LibAccCoverB (sumN)
open LibAccTernPar (sum_congr nz)
open LibAccJointZS (GP HM b2 b3 gh_le md_sum zsum two_pos three_pos)
open LibAccOddUnit (U Gu Hu pz pz1)
open LibAccOddUnitD (crt6g sum_mulR odd_mul)
open LibAccSqAdd (wAt)
open LibAccXm6W (cntGW)
open LibAccB2Walsh (cntB)
open LibAccFull1Chk (b2t)
open LibAccUnitW (wsum csum NotInL Nodup LtL)
open LibAccUnitCirc (DL)
open LibAccParCirc (GD prj NeutD)
open LibAccUnitBlkD (wD dD neut_ofD trk_l trk_r)
open LibAccUnitMk (sN Wsum selL look Inj wsum_W csum_W sel_W nodup_sel orient)
open LibAccUnitBlk (sum_sN sN_split sN_congr notin_gen le1_l le1_r)
open LibAccUnitFam (AllL dl_of fin_choice blk_lt blk_ne blk_ne2 add_cancel)
open LibAccUnitPad (all_selS ltl_of)
open LibAccIndepGreedy (rd cnt AllP FanL sumDeg)
open LibAccUnitPick (zlB ups)
open LibAccUnitWire (catU cnt_pos sumDegU_le)
open LibAccUnitW66 (fanU_of nodup_catU)

/-- odd_unitD, also recording that the unit lives on the block support. -/
theorem odd_unitSD (k S : Nat) (x bk : Nat → Nat → Nat) (delta : Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * k + 1 → t < k → md 2 (sumN (fun p => bk C p * x (S * C + p) t) S) = md 2 (delta t))
    (hodd : ∀ C, C < 2 * k + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ pf qf : Nat → Nat, (∀ i, pf i + qf i ≤ 1) ∧ (∀ i, pf i + qf i ≤ bk (dv S i) (md S i)) ∧
      (∀ t, t < k → md 6 (sumN (fun i => (pf i + 5 * qf i) * x i t) (S * (2 * k + 1))) = md 6 (3 * delta t)) ∧
      md 2 (sumN (fun i => pf i + qf i) (S * (2 * k + 1))) = 1 := by
  obtain ⟨L, hlen, hall, hdist, hrel⟩ := LibAccOddDep.odd_dep k (2 * k + 1) (U S x bk) (Nat.lt_succ_self _)
  have hs : ∀ C, LibAccListFun.cfL L C = 0 ∨ LibAccListFun.cfL L C = 1 ∨ LibAccListFun.cfL L C = 2 := fun C =>
    LibAccListFun.cf_le (fun z => z = 0 ∨ z = 1 ∨ z = 2) C (Or.inl rfl) L
      (LibAccOddDep.allL_mono (fun _ h => Or.inr h.2) L hall)
  have hlt : LibAccOddDep.AllL (fun y => y.1 < 2 * k + 1) L := LibAccOddDep.allL_mono (fun _ h => h.1) L hall
  have hrelC : ∀ t, t < k → md 3 (sumN (fun C => LibAccListFun.cfL L C * U S x bk C t) (2 * k + 1)) = 0 :=
    fun t ht => by rw [← LibAccListFun.sumL_eq (U S x bk) t (2 * k + 1) L hdist hlt]; exact hrel t ht
  have hlenE : sumN (fun C => nz (LibAccListFun.cfL L C) * 1) (2 * k + 1) = L.length :=
    LibAccListFun.len_eq (2 * k + 1) L hdist (LibAccOddDep.allL_mono (fun y h => ⟨h.1, fun e => by
        cases h.2 with
        | inl h1 => rw [h1] at e; exact Nat.noConfusion e
        | inr h2 => rw [h2] at e; exact Nat.noConfusion e⟩) L hall)
  have blk : ∀ f : Nat → Nat → Nat, sumN (fun i => f (dv S i) (md S i)) (S * (2 * k + 1)) =
      sumN (fun C => sumN (fun p => f C p) S) (2 * k + 1) := fun f => by
    rw [LibAccBlkSum.sum_blocks]
    exact sum_congr _ _ _ (fun C _ => sum_congr _ _ _ (fun p hp => by
      show f (dv S (S * C + p)) (md S (S * C + p)) = f C p
      rw [LibAccBlkSum.blk_dv _ _ _ hp, LibAccBlkSum.blk_md _ _ _ hp]))
  refine ⟨fun i => Gu bk L (dv S i) (md S i), fun i => Hu bk L (dv S i) (md S i), fun i => ?_, fun i => ?_, fun t ht => ?_, ?_⟩
  · exact gh_le _ _ _ _ (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (hb _ _))
  · exact LibAccUnitPad.gh_le0 _ _ _
  · have e := blk (fun C p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t)
    have e2 : sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1)) =
        sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x (S * dv S i + md S i) t) (S * (2 * k + 1)) :=
      sum_congr _ _ _ (fun i _ => by rw [← LibMod.spec S i])
    show md 6 (sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1))) = _
    rw [e2, e]
    refine crt6g _ _ ?_ ?_
    · have m2 : ∀ C, C < 2 * k + 1 → md 2 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) =
          md 2 (nz (LibAccListFun.cfL L C) * 1 * delta t) := fun C hC => by
          refine (b2 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
          rw [sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz1 _ _), ← md_mul_r two_pos, h2 C t hC ht,
            md_mul_r two_pos, Nat.mul_one]
      rw [md_sum 2 two_pos _ _ _ m2, sum_mulR, hlenE, odd_mul _ _ hlen,
        show 3 * delta t = delta t + 2 * delta t by lib_nat, LibMod.md_add_mul two_pos]
    · have m3 : ∀ C, C < 2 * k + 1 → md 3 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) =
          md 3 (LibAccListFun.cfL L C * U S x bk C t) := fun C _ => by
        refine (b3 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
        show _ = md 3 (LibAccListFun.cfL L C * md 3 (sumN (fun p => bk C p * x (S * C + p) t) S))
        rw [md_mul_r three_pos, sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz _ _)]
      rw [md_sum 3 three_pos _ _ _ m3, hrelC t ht, show 3 * delta t = 0 + 3 * delta t by lib_nat, LibMod.md_add_mul three_pos]
      rfl
  · have e := blk (fun C p => Gu bk L C p + Hu bk L C p)
    show md 2 (sumN (fun i => Gu bk L (dv S i) (md S i) + Hu bk L (dv S i) (md S i)) (S * (2 * k + 1))) = 1
    rw [e]
    have m2 : ∀ C, C < 2 * k + 1 → md 2 (sumN (fun p => Gu bk L C p + Hu bk L C p) S) =
        md 2 (nz (LibAccListFun.cfL L C) * 1) := fun C hC => by
      have q := b2 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun _ => 1) S 1 rfl
      have ea : sumN (fun p => (GP (LibAccListFun.cfL L C) (bk C) (fun _ => 0) p + 1 * HM (LibAccListFun.cfL L C) (bk C) (fun _ => 0) p) * 1) S =
          sumN (fun p => Gu bk L C p + Hu bk L C p) S :=
        sum_congr _ _ _ (fun p _ => by rw [Nat.one_mul, Nat.mul_one]; rfl)
      have eb : sumN (fun p => (bk C p + 0) * 1) S = sumN (bk C) S :=
        sum_congr _ _ _ (fun p _ => by rw [Nat.add_zero, Nat.mul_one])
      rw [ea, eb, ← md_mul_r two_pos, hodd C hC] at q
      exact q
    rw [md_sum 2 two_pos _ _ _ m2, hlenE]
    exact hlen

/-- unit_of_blocks with positions required below n only on the block support. -/
theorem unit_of_blocksSD (n : Nat) (L : List GD) (S : Nat) (idx : Nat → Nat)
    (hinj : Inj idx (S * (2 * L.length + 1))) (bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk C p * wAt (wD L t) (idx (S * C + p))) S) = md 2 (dD L t))
    (hodd : ∀ C, C < 2 * L.length + 1 → md 2 (sumN (bk C) S) = 1)
    (hn : ∀ i, i < S * (2 * L.length + 1) → bk (dv S i) (md S i) ≠ 0 → idx i < n) :
    ∃ u : LibAccUnitCirc.Unit, Nodup u.1 ∧ LtL n u.1 ∧ NeutD u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1 ∧
      (∀ q, (∀ i, i < S * (2 * L.length + 1) → idx i ≠ q) → NotInL q u.1) ∧
      (∀ P : Nat → Prop, (∀ i, i < S * (2 * L.length + 1) → bk (dv S i) (md S i) ≠ 0 → P (idx i)) → AllL P u.1) := by
  obtain ⟨pf, qf, hle, hsupp, hneu, hsz⟩ := odd_unitSD L.length S (fun i t => wAt (wD L t) (idx i)) bk (dD L) hb h2 hodd
  have hsp : ∀ i, pf i + qf i ≠ 0 → bk (dv S i) (md S i) ≠ 0 := fun i h e => h (Nat.le_antisymm (e ▸ hsupp i) (Nat.zero_le _))
  generalize S * (2 * L.length + 1) = N at hinj hneu hsz hn ⊢
  have hpf : ∀ i, pf i ≤ 1 := fun i => le1_l _ _ (hle i)
  have hqf : ∀ i, qf i ≤ 1 := fun i => le1_r _ _ (hle i)
  have zp : ∀ i, pf i + qf i = 0 → pf i = 0 := fun i e => LibAccUnitMk.rz _ _ (by rw [Nat.add_comm]; exact e)
  have zq : ∀ i, pf i + qf i = 0 → qf i = 0 := fun i e => LibAccUnitMk.rz _ _ e
  have wP : ∀ W : Nat → Nat, Wsum W (selL idx pf qf N) (fun p => look idx pf p N) = sN (fun i => pf i * W (idx i)) N :=
    fun W => sel_W idx pf qf pf W N hinj hpf zp N (Nat.le_refl N)
  have wQ : ∀ W : Nat → Nat, Wsum W (selL idx pf qf N) (fun p => look idx qf p N) = sN (fun i => qf i * W (idx i)) N :=
    fun W => sel_W idx pf qf qf W N hinj hqf zq N (Nat.le_refl N)
  have htrk : ∀ t, t < L.length →
      md 6 (sN (fun i => pf i * wAt (wD L t) (idx i)) N + 5 * sN (fun i => qf i * wAt (wD L t) (idx i)) N) =
        md 6 (3 * dD L t) := fun t ht => by
    have k := hneu t ht
    rw [sum_sN, sN_congr _ (fun i => pf i * wAt (wD L t) (idx i) + 5 * (qf i * wAt (wD L t) (idx i)))
      (fun i => by lib_nat), sN_split] at k
    exact k
  have hodd2 : md 2 (sN (fun i => pf i * 1) N + sN (fun i => qf i * 1) N) = 1 := by
    rw [sum_sN, sN_congr _ (fun i => pf i * 1 + 1 * (qf i * 1)) (fun i => by lib_nat), sN_split, Nat.one_mul] at hsz
    exact hsz
  have hnd := nodup_sel idx pf qf N hinj N (Nat.le_refl N)
  have hlt := ltl_of (selL idx pf qf N) (all_selS idx pf qf (fun q => q < n) N (fun i hi h => hn i hi (hsp i h)))
  have hni : ∀ q, (∀ i, i < N → idx i ≠ q) → NotInL q (selL idx pf qf N) := fun q h => notin_gen idx pf qf q N h
  cases orient _ _ hodd2 with
  | inl ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx qf p N, fun p => look idx pf p N), hnd, hlt, ?_, ?_, hni, fun P hP => all_selS idx pf qf P N (fun i hi h => hP i hi (hsp i h))⟩
    · refine neut_ofD _ L (fun t ht => ?_)
      show md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx pf p N)) =
        md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx qf p N) + 3 * dD L t)
      rw [wsum_W, wsum_W, wP, wQ]; exact trk_l _ _ _ (htrk t ht)
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx pf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx qf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho
  | inr ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx pf p N, fun p => look idx qf p N), hnd, hlt, ?_, ?_, hni, fun P hP => all_selS idx pf qf P N (fun i hi h => hP i hi (hsp i h))⟩
    · refine neut_ofD _ L (fun t ht => ?_)
      show md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx qf p N)) =
        md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx pf p N) + 3 * dD L t)
      rw [wsum_W, wsum_W, wP, wQ]; exact trk_r _ _ _ (htrk t ht)
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx qf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx pf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho


/-- unit_family with positions below n required only on block slots. -/
theorem unit_familySD (n : Nat) (L : List GD) (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m))
    (bk : Nat → Nat → Nat → Nat) (hb : ∀ j C p, bk j C p ≤ 1)
    (h2 : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk j C p * wAt (wD L t) (pos (S * (2 * L.length + 1) * j + (S * C + p)))) S) = md 2 (dD L t))
    (hodd : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (sumN (bk j C) S) = 1)
    (hn : ∀ j i, j < m → i < S * (2 * L.length + 1) → bk j (dv S i) (md S i) ≠ 0 →
      pos (S * (2 * L.length + 1) * j + i) < n) :
    ∃ U : Nat → LibAccUnitCirc.Unit,
      (∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ NeutD (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1) ∧
      (∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1) := by
  generalize hN : S * (2 * L.length + 1) = N at hinj h2 hn
  let Q : Nat → LibAccUnitCirc.Unit → Prop := fun j u =>
    (Nodup u.1 ∧ LtL n u.1 ∧ NeutD u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) ∧
    (∀ e, (∀ i, i < N → pos (N * j + i) ≠ e) → NotInL e u.1) ∧
    (∀ P : Nat → Prop, (∀ i, i < N → bk j (dv S i) (md S i) ≠ 0 → P (pos (N * j + i))) → AllL P u.1)
  have hex : ∀ j, j < m → ∃ u, Q j u := fun j hj => by
    have hij : Inj (fun i => pos (N * j + i)) (S * (2 * L.length + 1)) := by
      rw [hN]
      intro i i' hi hi' e
      have := hinj _ _ (blk_lt N j i m hj hi) (blk_lt N j i' m hj hi') e
      exact add_cancel _ _ _ this
    obtain ⟨u, a, b, c, d, e, f⟩ := unit_of_blocksSD n L S (fun i => pos (N * j + i)) hij (bk j) (hb j)
      (fun C t hC ht => h2 j C t hj hC ht) (fun C hC => hodd j C hj hC) (fun i hi hb0 => hn j i hj (by rw [← hN]; exact hi) hb0)
    exact ⟨u, ⟨a, b, c, d⟩, fun q hq => e q (by rw [hN]; exact hq), fun P hP => f P (by rw [hN]; exact hP)⟩
  obtain ⟨U, hU⟩ := fin_choice Q m hex
  refine ⟨U, fun j hj => (hU j hj).1, fun p q hp hq hpq => ?_⟩
  refine dl_of (U q).1 (fun e => ∀ i, i < N → pos (N * q + i) ≠ e) (hU q hq).2.1 (U p).1 ?_
  refine (hU p hp).2.2 _ (fun i hi _ i' hi' e => ?_)
  have := hinj _ _ (blk_lt N q i' m hq hi') (blk_lt N p i m hp hi) e
  exact blk_ne2 N q p i' i hi' hi (fun z => hpq z.symm) this


/-- w66_units with positions below n required only on block slots. -/
theorem w66_unitsSD (n : Nat) (L : List GD) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW (prj L) x + cntGW G x)) = b2t (cntB x))
    (x : List Bool) (hx : x.length = n) (D : Nat) (hfan : ∀ l : List Nat, Nodup l → FanL D l G)
    (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m))
    (bk : Nat → Nat → Nat → Nat) (hb : ∀ j C p, bk j C p ≤ 1)
    (h2 : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk j C p * wAt (wD L t) (pos (S * (2 * L.length + 1) * j + (S * C + p)))) S) = md 2 (dD L t))
    (hodd : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (sumN (bk j C) S) = 1)
    (hn : ∀ j i, j < m → i < S * (2 * L.length + 1) → bk j (dv S i) (md S i) ≠ 0 →
      pos (S * (2 * L.length + 1) * j + i) < n) :
    ∃ ps : List Nat, Nodup ps ∧ LtL n ps ∧
      ∀ t : Nat, m * (t + 1) ≤ sumDeg G ps + 11 * (t * D + 2) * (t + 1) := by
  obtain ⟨U, hu, hdis⟩ := unit_familySD n L S m pos hinj bk hb h2 hodd hn
  have hnd := nodup_catU U m (fun j hj => (hu j hj).1) hdis m (Nat.le_refl m)
  refine ⟨catU U (ups m), hnd, LibAccUnitW66.w66_units.lt_catU n U m (fun j hj => (hu j hj).2.1) m (Nat.le_refl m), fun t => ?_⟩
  exact Nat.le_trans (LibAccParCount.unit_countD n L G psi hc x hx U m D t hu hdis (fanU_of D U _ G (hfan _ hnd)))
    (Nat.add_le_add_right (sumDegU_le G U (ups m)) _)

end LibAccParFam

#print axioms LibAccParFam.odd_unitSD
#print axioms LibAccParFam.unit_of_blocksSD
#print axioms LibAccParFam.unit_familySD
#print axioms LibAccParFam.w66_unitsSD

/-
  lib/acc/AccUnitPad.lean — T46 shared library, P vs NP cell 5' (round 1311, units from padded windows).
  odd_unitS: AccOddUnit.odd_unit plus pf i + qf i <= bk (dv S i) (md S i) (the unit lives on the block support).
  unit_of_blocksS: AccUnitBlk.unit_of_blocks where the placement idx need only land below n on block positions
  (bk != 0); padding slots of a window may point anywhere (e.g. to n + i), since the unit never uses them. Also
  records that every unit position is a placed block position (AllL). This lets windows be smaller blocks padded to a
  common size S. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitFam
namespace LibAccUnitPad
open LibMod (md dv md_lt md_mul_r)
open LibAccCoverB (sumN)
open LibAccTernPar (sum_congr nz)
open LibAccJointZS (GP HM b2 b3 gh_le md_sum zsum two_pos three_pos)
open LibAccOddUnit (U Gu Hu pz pz1)
open LibAccSqAdd (wAt)
open LibAccUnitW (wsum csum NotInL Nodup LtL)
open LibAccUnitCirc (Neut)
open LibAccUnitMk (sN Wsum selL look Inj wsum_W csum_W sel_W nodup_sel orient neutral_md)
open LibAccUnitBlk (nthW sum_sN sN_split sN_congr neut_of notin_gen le1_l le1_r)
open LibAccUnitFam (AllL)

theorem gh_le0 (s : Nat) (P : Nat → Nat) (p : Nat) : GP s P (fun _ => 0) p + HM s P (fun _ => 0) p ≤ P p := by
  unfold GP HM
  cases Nat.beq s 1
  · cases Nat.beq s 2
    · exact Nat.zero_le _
    · show 0 + P p ≤ P p; rw [Nat.zero_add]; exact Nat.le_refl _
  · show P p + 0 ≤ P p; rw [Nat.add_zero]; exact Nat.le_refl _

/-- odd_unit, also recording that the unit lives on the block support. -/
theorem odd_unitS (k S : Nat) (x bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * k + 1 → t < k → md 2 (sumN (fun p => bk C p * x (S * C + p) t) S) = 0)
    (hodd : ∀ C, C < 2 * k + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ pf qf : Nat → Nat, (∀ i, pf i + qf i ≤ 1) ∧ (∀ i, pf i + qf i ≤ bk (dv S i) (md S i)) ∧
      (∀ t, t < k → md 6 (sumN (fun i => (pf i + 5 * qf i) * x i t) (S * (2 * k + 1))) = 0) ∧
      md 2 (sumN (fun i => pf i + qf i) (S * (2 * k + 1))) = 1 := by
  obtain ⟨L, hlen, hall, hdist, hrel⟩ := LibAccOddDep.odd_dep k (2 * k + 1) (U S x bk) (Nat.lt_succ_self _)
  have hs : ∀ C, LibAccListFun.cfL L C = 0 ∨ LibAccListFun.cfL L C = 1 ∨ LibAccListFun.cfL L C = 2 := fun C =>
    LibAccListFun.cf_le (fun z => z = 0 ∨ z = 1 ∨ z = 2) C (Or.inl rfl) L
      (LibAccOddDep.allL_mono (fun _ h => Or.inr h.2) L hall)
  have hlt : LibAccOddDep.AllL (fun y => y.1 < 2 * k + 1) L := LibAccOddDep.allL_mono (fun _ h => h.1) L hall
  have hrelC : ∀ t, t < k → md 3 (sumN (fun C => LibAccListFun.cfL L C * U S x bk C t) (2 * k + 1)) = 0 :=
    fun t ht => by rw [← LibAccListFun.sumL_eq (U S x bk) t (2 * k + 1) L hdist hlt]; exact hrel t ht
  have blk : ∀ f : Nat → Nat → Nat, sumN (fun i => f (dv S i) (md S i)) (S * (2 * k + 1)) =
      sumN (fun C => sumN (fun p => f C p) S) (2 * k + 1) := fun f => by
    rw [LibAccBlkSum.sum_blocks]
    exact sum_congr _ _ _ (fun C _ => sum_congr _ _ _ (fun p hp => by
      show f (dv S (S * C + p)) (md S (S * C + p)) = f C p
      rw [LibAccBlkSum.blk_dv _ _ _ hp, LibAccBlkSum.blk_md _ _ _ hp]))
  refine ⟨fun i => Gu bk L (dv S i) (md S i), fun i => Hu bk L (dv S i) (md S i), fun i => ?_, fun i => ?_, fun t ht => ?_, ?_⟩
  · exact gh_le _ _ _ _ (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) (hb _ _))
  · exact gh_le0 _ _ _
  · have e := blk (fun C p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t)
    have e2 : sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1)) =
        sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x (S * dv S i + md S i) t) (S * (2 * k + 1)) :=
      sum_congr _ _ _ (fun i _ => by rw [← LibMod.spec S i])
    show md 6 (sumN (fun i => (Gu bk L (dv S i) (md S i) + 5 * Hu bk L (dv S i) (md S i)) * x i t) (S * (2 * k + 1))) = 0
    rw [e2, e]
    refine LibAccBlkSum.crt6 _ ?_ ?_
    · have m2 : ∀ C, C < 2 * k + 1 → md 2 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) = md 2 0 :=
        fun C hC => by
          refine (b2 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
          rw [sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz1 _ _), ← md_mul_r two_pos, h2 C t hC ht,
            Nat.mul_zero]
      rw [md_sum 2 two_pos _ (fun _ => 0) _ m2, zsum]; rfl
    · have m3 : ∀ C, C < 2 * k + 1 → md 3 (sumN (fun p => (Gu bk L C p + 5 * Hu bk L C p) * x (S * C + p) t) S) =
          md 3 (LibAccListFun.cfL L C * U S x bk C t) := fun C _ => by
        refine (b3 (LibAccListFun.cfL L C) (hs C) (bk C) (fun _ => 0) (fun p => x (S * C + p) t) S 5 rfl).trans ?_
        show _ = md 3 (LibAccListFun.cfL L C * md 3 (sumN (fun p => bk C p * x (S * C + p) t) S))
        rw [md_mul_r three_pos, sum_congr _ (fun p => bk C p * x (S * C + p) t) _ (fun p _ => pz _ _)]
      rw [md_sum 3 three_pos _ _ _ m3]
      exact hrelC t ht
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
    rw [md_sum 2 two_pos _ _ _ m2,
      LibAccListFun.len_eq (2 * k + 1) L hdist (LibAccOddDep.allL_mono (fun y h => ⟨h.1, fun e => by
        cases h.2 with
        | inl h1 => rw [h1] at e; exact Nat.noConfusion e
        | inr h2 => rw [h2] at e; exact Nat.noConfusion e⟩) L hall)]
    exact hlen


theorem all_selS (idx pf qf : Nat → Nat) (P : Nat → Prop) : ∀ N : Nat, (∀ i, i < N → pf i + qf i ≠ 0 → P (idx i)) →
    AllL P (selL idx pf qf N)
  | 0, _ => trivial
  | N + 1, h => by
    show AllL P (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N))
    have ih := all_selS idx pf qf P N (fun i hi => h i (Nat.lt_succ_of_lt hi))
    cases e : Nat.beq (pf N + qf N) 0
    · exact ⟨h N (Nat.lt_succ_self N) (fun z => by rw [z] at e; exact Bool.noConfusion e), ih⟩
    · exact ih

theorem ltl_of {n : Nat} : ∀ ps : List Nat, AllL (fun q => q < n) ps → LtL n ps
  | [], _ => trivial
  | _ :: ps, h => ⟨h.1, ltl_of ps h.2⟩

/-- unit_of_blocks with positions required below n only on the block support. -/
theorem unit_of_blocksS (n : Nat) (L : List (List Nat × Nat)) (S : Nat) (idx : Nat → Nat)
    (hinj : Inj idx (S * (2 * L.length + 1))) (bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk C p * wAt (nthW L t) (idx (S * C + p))) S) = 0)
    (hodd : ∀ C, C < 2 * L.length + 1 → md 2 (sumN (bk C) S) = 1)
    (hn : ∀ i, i < S * (2 * L.length + 1) → bk (dv S i) (md S i) ≠ 0 → idx i < n) :
    ∃ u : LibAccUnitCirc.Unit, Nodup u.1 ∧ LtL n u.1 ∧ Neut u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1 ∧
      (∀ q, (∀ i, i < S * (2 * L.length + 1) → idx i ≠ q) → NotInL q u.1) ∧
      (∀ P : Nat → Prop, (∀ i, i < S * (2 * L.length + 1) → bk (dv S i) (md S i) ≠ 0 → P (idx i)) → AllL P u.1) := by
  obtain ⟨pf, qf, hle, hsupp, hneu, hsz⟩ := odd_unitS L.length S (fun i t => wAt (nthW L t) (idx i)) bk hb h2 hodd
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
  have hneut : ∀ t, t < L.length →
      md 6 (sN (fun i => pf i * wAt (nthW L t) (idx i)) N) = md 6 (sN (fun i => qf i * wAt (nthW L t) (idx i)) N) := fun t ht => by
    have k := hneu t ht
    rw [sum_sN, sN_congr _ (fun i => pf i * wAt (nthW L t) (idx i) + 5 * (qf i * wAt (nthW L t) (idx i)))
      (fun i => by lib_nat), sN_split] at k
    exact neutral_md _ _ k
  have hodd2 : md 2 (sN (fun i => pf i * 1) N + sN (fun i => qf i * 1) N) = 1 := by
    rw [sum_sN, sN_congr _ (fun i => pf i * 1 + 1 * (qf i * 1)) (fun i => by lib_nat), sN_split, Nat.one_mul] at hsz
    exact hsz
  have hnd := nodup_sel idx pf qf N hinj N (Nat.le_refl N)
  have hlt := ltl_of (selL idx pf qf N) (all_selS idx pf qf (fun q => q < n) N (fun i hi h => hn i hi (hsp i h)))
  have hni : ∀ q, (∀ i, i < N → idx i ≠ q) → NotInL q (selL idx pf qf N) := fun q h => notin_gen idx pf qf q N h
  cases orient _ _ hodd2 with
  | inl ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx qf p N, fun p => look idx pf p N), hnd, hlt, ?_, ?_, hni, fun P hP => all_selS idx pf qf P N (fun i hi h => hP i hi (hsp i h))⟩
    · refine neut_of _ L (fun t ht => ?_)
      show md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx pf p N)) =
        md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx qf p N))
      rw [wsum_W, wsum_W, wP, wQ]; exact hneut t ht
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx pf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx qf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho
  | inr ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx pf p N, fun p => look idx qf p N), hnd, hlt, ?_, ?_, hni, fun P hP => all_selS idx pf qf P N (fun i hi h => hP i hi (hsp i h))⟩
    · refine neut_of _ L (fun t ht => ?_)
      show md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx qf p N)) =
        md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx pf p N))
      rw [wsum_W, wsum_W, wP, wQ]; exact (hneut t ht).symm
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx qf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx pf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho


end LibAccUnitPad

#print axioms LibAccUnitPad.gh_le0
#print axioms LibAccUnitPad.odd_unitS
#print axioms LibAccUnitPad.all_selS
#print axioms LibAccUnitPad.ltl_of
#print axioms LibAccUnitPad.unit_of_blocksS

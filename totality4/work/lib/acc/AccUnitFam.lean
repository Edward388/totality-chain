/-
  lib/acc/AccUnitFam.lean — T46 shared library, P vs NP cell 5' (round 1301, unit route for W66, a family of units).
  unit_family: an injective placement pos of m blocks of N = S (2k+1) indices on inputs below n (block j uses
  pos (N j + i), i < N), with the odd mod-2 block hypotheses of AccUnitBlk in every window of every block, gives
  units U j (j < m) with all per-unit conditions of AccUnitDeg.unit_count and pairwise disjoint positions.
  The choice of U is constructive: finite choice by induction (fin_choice), no axiom of choice.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccUnitBlk
namespace LibAccUnitFam
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccUnitW (wsum csum NotInL Nodup LtL)
open LibAccUnitCirc (Neut DL)
open LibAccUnitMk (sN Wsum selL look Inj wsum_W csum_W sel_W nodup_sel lt_sel orient neutral_md)
open LibAccUnitBlk (nthW sum_sN sN_split sN_congr neut_of notin_gen le1_l le1_r)

def AllL (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | i :: ps => P i ∧ AllL P ps

theorem all_sel (idx pf qf : Nat → Nat) (P : Nat → Prop) : ∀ N : Nat, (∀ i, i < N → P (idx i)) → AllL P (selL idx pf qf N)
  | 0, _ => trivial
  | N + 1, h => by
    show AllL P (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N))
    have ih := all_sel idx pf qf P N (fun i hi => h i (Nat.lt_succ_of_lt hi))
    cases Nat.beq (pf N + qf N) 0
    · exact ⟨h N (Nat.lt_succ_self N), ih⟩
    · exact ih

/-- unit_of_blocks, also recording that every position is a placed index (any property of all placed indices holds). -/
theorem unit_of_blocksR (n : Nat) (L : List (List Nat × Nat)) (S : Nat) (idx : Nat → Nat)
    (hinj : Inj idx (S * (2 * L.length + 1))) (hn : ∀ i, idx i < n) (bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk C p * wAt (nthW L t) (idx (S * C + p))) S) = 0)
    (hodd : ∀ C, C < 2 * L.length + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ u : LibAccUnitCirc.Unit, Nodup u.1 ∧ LtL n u.1 ∧ Neut u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1 ∧
      (∀ q, (∀ i, i < S * (2 * L.length + 1) → idx i ≠ q) → NotInL q u.1) ∧
      (∀ P : Nat → Prop, (∀ i, i < S * (2 * L.length + 1) → P (idx i)) → AllL P u.1) := by
  obtain ⟨pf, qf, hle, hneu, hsz⟩ := LibAccOddUnit.odd_unit L.length S (fun i t => wAt (nthW L t) (idx i)) bk hb h2 hodd
  generalize S * (2 * L.length + 1) = N at hinj hneu hsz ⊢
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
  have hlt := lt_sel idx pf qf n hn N
  have hni : ∀ q, (∀ i, i < N → idx i ≠ q) → NotInL q (selL idx pf qf N) := fun q h => notin_gen idx pf qf q N h
  cases orient _ _ hodd2 with
  | inl ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx qf p N, fun p => look idx pf p N), hnd, hlt, ?_, ?_, hni, fun P hP => all_sel idx pf qf P N hP⟩
    · refine neut_of _ L (fun t ht => ?_)
      show md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx pf p N)) =
        md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx qf p N))
      rw [wsum_W, wsum_W, wP, wQ]; exact hneut t ht
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx pf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx qf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho
  | inr ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx pf p N, fun p => look idx qf p N), hnd, hlt, ?_, ?_, hni, fun P hP => all_sel idx pf qf P N hP⟩
    · refine neut_of _ L (fun t ht => ?_)
      show md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx qf p N)) =
        md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx pf p N))
      rw [wsum_W, wsum_W, wP, wQ]; exact (hneut t ht).symm
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx qf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx pf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho


theorem add_cancel (b c : Nat) : ∀ a : Nat, a + b = a + c → b = c
  | 0, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, h => add_cancel b c a (Nat.succ.inj (by rw [← Nat.succ_add, ← Nat.succ_add]; exact h))

theorem dl_of (qs : List Nat) (Q : Nat → Prop) (hq : ∀ e, Q e → NotInL e qs) : ∀ ps : List Nat, AllL Q ps → DL qs ps
  | [], _ => trivial
  | _ :: ps, h => ⟨hq _ h.1, dl_of qs Q hq ps h.2⟩

theorem fin_choice (Q : Nat → LibAccUnitCirc.Unit → Prop) :
    ∀ m : Nat, (∀ j, j < m → ∃ u, Q j u) → ∃ U : Nat → LibAccUnitCirc.Unit, ∀ j, j < m → Q j (U j)
  | 0, _ => ⟨fun _ => ([], fun _ => false, fun _ => false), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1, h => by
    obtain ⟨U, hU⟩ := fin_choice Q m (fun j hj => h j (Nat.lt_succ_of_lt hj))
    obtain ⟨u, hu⟩ := h m (Nat.lt_succ_self m)
    refine ⟨fun j => cond (Nat.beq j m) u (U j), fun j hj => ?_⟩
    show Q j (cond (Nat.beq j m) u (U j))
    cases e : Nat.beq j m
    · show Q j (cond false u (U j))
      have hne : j ≠ m := fun q => by rw [q, LibMod.beq_self] at e; exact Bool.noConfusion e
      cases Nat.lt_or_ge j m with
      | inl q => exact hU j q
      | inr q => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ hj) q) hne
    · show Q j (cond true u (U j))
      rw [Nat.eq_of_beq_eq_true e]; exact hu

theorem blk_lt (N j i m : Nat) (hj : j < m) (hi : i < N) : N * j + i < N * m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (N * j))
    (Nat.le_trans (Nat.le_of_eq (Nat.mul_succ N j).symm) (Nat.mul_le_mul_left N hj))

theorem blk_ne (N p q i i' : Nat) (hi : i < N) (_hi' : i' < N) (hpq : p < q) : N * p + i ≠ N * q + i' := fun e => by
  have a : N * p + i < N * q := blk_lt N p i q hpq hi
  exact absurd (e ▸ a) (Nat.not_lt_of_le (Nat.le_add_right _ _))

theorem blk_ne2 (N p q i i' : Nat) (hi : i < N) (hi' : i' < N) (hpq : p ≠ q) : N * p + i ≠ N * q + i' := by
  cases Nat.lt_or_ge p q with
  | inl h => exact blk_ne N p q i i' hi hi' h
  | inr h =>
    have h' : q < p := Nat.lt_of_le_of_ne h (fun e => hpq e.symm)
    exact fun e => blk_ne N q p i' i hi' hi h' e.symm

/-- **unit_family.** -/
theorem unit_family (n : Nat) (L : List (List Nat × Nat)) (S m : Nat) (pos : Nat → Nat)
    (hinj : Inj pos (S * (2 * L.length + 1) * m)) (hn : ∀ i, pos i < n)
    (bk : Nat → Nat → Nat → Nat) (hb : ∀ j C p, bk j C p ≤ 1)
    (h2 : ∀ j C t, j < m → C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk j C p * wAt (nthW L t) (pos (S * (2 * L.length + 1) * j + (S * C + p)))) S) = 0)
    (hodd : ∀ j C, j < m → C < 2 * L.length + 1 → md 2 (sumN (bk j C) S) = 1) :
    ∃ U : Nat → LibAccUnitCirc.Unit,
      (∀ j, j < m → Nodup (U j).1 ∧ LtL n (U j).1 ∧ Neut (U j) L ∧ md 4 (csum (U j).1 (U j).2.2 + 3 * csum (U j).1 (U j).2.1) = 1) ∧
      (∀ p q, p < m → q < m → p ≠ q → DL (U q).1 (U p).1) := by
  generalize hN : S * (2 * L.length + 1) = N at hinj h2
  let Q : Nat → LibAccUnitCirc.Unit → Prop := fun j u =>
    (Nodup u.1 ∧ LtL n u.1 ∧ Neut u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1) ∧
    (∀ e, (∀ i, i < N → pos (N * j + i) ≠ e) → NotInL e u.1) ∧
    (∀ P : Nat → Prop, (∀ i, i < N → P (pos (N * j + i))) → AllL P u.1)
  have hex : ∀ j, j < m → ∃ u, Q j u := fun j hj => by
    have hij : Inj (fun i => pos (N * j + i)) (S * (2 * L.length + 1)) := by
      rw [hN]
      intro i i' hi hi' e
      have := hinj _ _ (blk_lt N j i m hj hi) (blk_lt N j i' m hj hi') e
      exact add_cancel _ _ _ this
    obtain ⟨u, a, b, c, d, e, f⟩ := unit_of_blocksR n L S (fun i => pos (N * j + i)) hij (fun i => hn _) (bk j) (hb j)
      (fun C t hC ht => h2 j C t hj hC ht) (fun C hC => hodd j C hj hC)
    exact ⟨u, ⟨a, b, c, d⟩, fun q hq => e q (by rw [hN]; exact hq), fun P hP => f P (by rw [hN]; exact hP)⟩
  obtain ⟨U, hU⟩ := fin_choice Q m hex
  refine ⟨U, fun j hj => (hU j hj).1, fun p q hp hq hpq => ?_⟩
  refine dl_of (U q).1 (fun e => ∀ i, i < N → pos (N * q + i) ≠ e) (hU q hq).2.1 (U p).1 ?_
  refine (hU p hp).2.2 _ (fun i hi i' hi' e => ?_)
  have := hinj _ _ (blk_lt N q i' m hq hi') (blk_lt N p i m hp hi) e
  exact blk_ne2 N q p i' i hi' hi (fun z => hpq z.symm) this

end LibAccUnitFam

#print axioms LibAccUnitFam.all_sel
#print axioms LibAccUnitFam.unit_of_blocksR
#print axioms LibAccUnitFam.add_cancel
#print axioms LibAccUnitFam.dl_of
#print axioms LibAccUnitFam.fin_choice
#print axioms LibAccUnitFam.blk_lt
#print axioms LibAccUnitFam.blk_ne
#print axioms LibAccUnitFam.blk_ne2
#print axioms LibAccUnitFam.unit_family

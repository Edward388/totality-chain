/-
  lib/acc/AccUnitBlk.lean — T46 shared library, P vs NP cell 5' (round 1295, unit route for W66, one unit from blocks).
  unit_of_blocks: let L be the large gates (k = |L|), idx an injective placement of S (2k+1) indices on inputs below n,
  and suppose each of the 2k+1 windows of S indices has a 0/1 block of odd size whose weights sum to 0 mod 2 at every
  large gate. Then there is a unit (positions, state a, state b) with distinct positions below n, all of them placed
  indices (unit_pos), neutral on every large gate, and with count step 1 mod 4 -- the per-unit conditions of
  AccUnitCirc.PW. Combines AccOddUnit.odd_unit, AccUnitMk (sel_W, orient, neutral_md).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOddUnit
import lib.acc.AccUnitMk
namespace LibAccUnitBlk
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccUnitW (wsum csum NotInL Nodup LtL)
open LibAccUnitCirc (Neut)
open LibAccUnitMk (sN Wsum selL look Inj wsum_W csum_W sel_W nodup_sel lt_sel orient neutral_md)

def nthW : List (List Nat × Nat) → Nat → List Nat
  | [], _ => []
  | g :: _, 0 => g.1
  | _ :: L, t + 1 => nthW L t

theorem sum_sN (f : Nat → Nat) : ∀ n : Nat, sumN f n = sN f n
  | 0 => rfl
  | n + 1 => by show sumN f n + f n = sN f n + f n; rw [sum_sN f n]

theorem sN_split (f g : Nat → Nat) (c : Nat) : ∀ n : Nat, sN (fun i => (f i + c * g i)) n = sN f n + c * sN g n
  | 0 => rfl
  | n + 1 => by
    show sN (fun i => (f i + c * g i)) n + (f n + c * g n) = sN f n + f n + c * (sN g n + g n)
    rw [sN_split f g c n]; lib_nat

theorem sN_congr (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ n : Nat, sN f n = sN g n
  | 0 => rfl
  | n + 1 => by show sN f n + f n = sN g n + g n; rw [sN_congr f g h n, h n]

theorem neut_of (u : LibAccUnitCirc.Unit) : ∀ L : List (List Nat × Nat),
    (∀ t, t < L.length → md 6 (wsum (nthW L t) u.1 u.2.2) = md 6 (wsum (nthW L t) u.1 u.2.1)) → Neut u L
  | [], _ => trivial
  | _ :: L, h => ⟨h 0 (Nat.succ_pos _), neut_of u L (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))⟩

theorem notin_gen (idx pf qf : Nat → Nat) (q : Nat) : ∀ N : Nat, (∀ i, i < N → idx i ≠ q) → NotInL q (selL idx pf qf N)
  | 0, _ => trivial
  | N + 1, h => by
    show NotInL q (cond (Nat.beq (pf N + qf N) 0) (selL idx pf qf N) (idx N :: selL idx pf qf N))
    have ih := notin_gen idx pf qf q N (fun i hi => h i (Nat.lt_succ_of_lt hi))
    cases Nat.beq (pf N + qf N) 0
    · exact ⟨fun e => h N (Nat.lt_succ_self N) e.symm, ih⟩
    · exact ih

theorem le1_l (a b : Nat) (h : a + b ≤ 1) : a ≤ 1 := Nat.le_trans (Nat.le_add_right a b) h
theorem le1_r (a b : Nat) (h : a + b ≤ 1) : b ≤ 1 := Nat.le_trans (Nat.le_add_left b a) h

/-- **unit_of_blocks.** -/
theorem unit_of_blocks (n : Nat) (L : List (List Nat × Nat)) (S : Nat) (idx : Nat → Nat)
    (hinj : Inj idx (S * (2 * L.length + 1))) (hn : ∀ i, idx i < n) (bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk C p * wAt (nthW L t) (idx (S * C + p))) S) = 0)
    (hodd : ∀ C, C < 2 * L.length + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ u : LibAccUnitCirc.Unit, Nodup u.1 ∧ LtL n u.1 ∧ Neut u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1 ∧
      (∀ q, (∀ i, i < S * (2 * L.length + 1) → idx i ≠ q) → NotInL q u.1) := by
  obtain ⟨pf, qf, hle, hneu, hsz⟩ := LibAccOddUnit.odd_unit L.length S (fun i t => wAt (nthW L t) (idx i)) bk hb h2 hodd
  generalize S * (2 * L.length + 1) = N at hinj hneu hsz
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
    refine ⟨(selL idx pf qf N, fun p => look idx qf p N, fun p => look idx pf p N), hnd, hlt, ?_, ?_, hni⟩
    · refine neut_of _ L (fun t ht => ?_)
      show md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx pf p N)) =
        md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx qf p N))
      rw [wsum_W, wsum_W, wP, wQ]; exact hneut t ht
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx pf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx qf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho
  | inr ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx pf p N, fun p => look idx qf p N), hnd, hlt, ?_, ?_, hni⟩
    · refine neut_of _ L (fun t ht => ?_)
      show md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx qf p N)) =
        md 6 (wsum (nthW L t) (selL idx pf qf N) (fun p => look idx pf p N))
      rw [wsum_W, wsum_W, wP, wQ]; exact (hneut t ht).symm
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx qf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx pf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho

end LibAccUnitBlk

#print axioms LibAccUnitBlk.sum_sN
#print axioms LibAccUnitBlk.sN_split
#print axioms LibAccUnitBlk.sN_congr
#print axioms LibAccUnitBlk.neut_of
#print axioms LibAccUnitBlk.notin_gen
#print axioms LibAccUnitBlk.le1_l
#print axioms LibAccUnitBlk.le1_r
#print axioms LibAccUnitBlk.unit_of_blocks

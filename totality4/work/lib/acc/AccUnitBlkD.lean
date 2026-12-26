/-
  lib/acc/AccUnitBlkD.lean — T46 shared library, P vs NP cell 5' (round 1322, one parity-tracking unit from blocks).
  unit_of_blocksD: as AccUnitBlk.unit_of_blocks, for large gates with tracking bits (AccParCirc.GD), when the block
  of every window has mod-2 weight sum d at each large gate (d its tracking bit) and odd size: there is a unit with
  distinct positions below n, all placed indices, d-tracking on every large gate (AccParCirc.NeutD), count step
  1 mod 4. Uses AccOddUnitD.odd_unitD. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOddUnitD
import lib.acc.AccUnitBlk
import lib.acc.AccParCirc
namespace LibAccUnitBlkD
open LibMod (md)
open LibAccCoverB (sumN)
open LibAccSqAdd (wAt)
open LibAccUnitW (wsum csum NotInL Nodup LtL)
open LibAccParCirc (GD prj NeutD)
open LibAccUnitMk (sN Wsum selL look Inj wsum_W csum_W sel_W nodup_sel lt_sel orient)
open LibAccUnitBlk (sum_sN sN_congr sN_split notin_gen le1_l le1_r)

def wD : List GD → Nat → List Nat
  | [], _ => []
  | g :: _, 0 => g.1
  | _ :: L, t + 1 => wD L t

def dD : List GD → Nat → Nat
  | [], _ => 0
  | g :: _, 0 => g.2.2
  | _ :: L, t + 1 => dD L t

theorem neut_ofD (u : LibAccUnitCirc.Unit) : ∀ L : List GD,
    (∀ t, t < L.length → md 6 (wsum (wD L t) u.1 u.2.2) = md 6 (wsum (wD L t) u.1 u.2.1 + 3 * dD L t)) → NeutD u L
  | [], _ => trivial
  | _ :: L, h => ⟨h 0 (Nat.succ_pos _), neut_ofD u L (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))⟩

theorem six_pos : 0 < 6 := Nat.succ_pos 5

theorem trk_l (P Q d : Nat) (h : md 6 (P + 5 * Q) = md 6 (3 * d)) : md 6 P = md 6 (Q + 3 * d) := by
  rw [← LibMod.md_add_mul six_pos P Q, show P + 6 * Q = (P + 5 * Q) + Q by lib_nat, ← LibMod.md_add_l six_pos, h,
    LibMod.md_add_l six_pos, Nat.add_comm]

theorem trk_r (P Q d : Nat) (h : md 6 (P + 5 * Q) = md 6 (3 * d)) : md 6 Q = md 6 (P + 3 * d) := by
  have a := trk_l P Q d h
  rw [← LibMod.md_add_l six_pos, a, LibMod.md_add_l six_pos, show Q + 3 * d + 3 * d = Q + 6 * d by lib_nat,
    LibMod.md_add_mul six_pos]

/-- **unit_of_blocksD.** -/
theorem unit_of_blocksD (n : Nat) (L : List GD) (S : Nat) (idx : Nat → Nat)
    (hinj : Inj idx (S * (2 * L.length + 1))) (hn : ∀ i, idx i < n) (bk : Nat → Nat → Nat) (hb : ∀ C p, bk C p ≤ 1)
    (h2 : ∀ C t, C < 2 * L.length + 1 → t < L.length →
      md 2 (sumN (fun p => bk C p * wAt (wD L t) (idx (S * C + p))) S) = md 2 (dD L t))
    (hodd : ∀ C, C < 2 * L.length + 1 → md 2 (sumN (bk C) S) = 1) :
    ∃ u : LibAccUnitCirc.Unit, Nodup u.1 ∧ LtL n u.1 ∧ NeutD u L ∧ md 4 (csum u.1 u.2.2 + 3 * csum u.1 u.2.1) = 1 ∧
      (∀ q, (∀ i, i < S * (2 * L.length + 1) → idx i ≠ q) → NotInL q u.1) := by
  obtain ⟨pf, qf, hle, hneu, hsz⟩ := LibAccOddUnitD.odd_unitD L.length S (fun i t => wAt (wD L t) (idx i)) bk (dD L) hb h2 hodd
  generalize S * (2 * L.length + 1) = N at hinj hneu hsz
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
  have hlt := lt_sel idx pf qf n hn N
  have hni : ∀ q, (∀ i, i < N → idx i ≠ q) → NotInL q (selL idx pf qf N) := fun q h => notin_gen idx pf qf q N h
  cases orient _ _ hodd2 with
  | inl ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx qf p N, fun p => look idx pf p N), hnd, hlt, ?_, ?_, hni⟩
    · refine neut_ofD _ L (fun t ht => ?_)
      show md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx pf p N)) =
        md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx qf p N) + 3 * dD L t)
      rw [wsum_W, wsum_W, wP, wQ]; exact trk_l _ _ _ (htrk t ht)
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx pf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx qf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho
  | inr ho =>
    refine ⟨(selL idx pf qf N, fun p => look idx pf p N, fun p => look idx qf p N), hnd, hlt, ?_, ?_, hni⟩
    · refine neut_ofD _ L (fun t ht => ?_)
      show md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx qf p N)) =
        md 6 (wsum (wD L t) (selL idx pf qf N) (fun p => look idx pf p N) + 3 * dD L t)
      rw [wsum_W, wsum_W, wP, wQ]; exact trk_r _ _ _ (htrk t ht)
    · show md 4 (csum (selL idx pf qf N) (fun p => look idx qf p N) + 3 * csum (selL idx pf qf N) (fun p => look idx pf p N)) = 1
      rw [csum_W, csum_W, wP, wQ]; exact ho

end LibAccUnitBlkD

#print axioms LibAccUnitBlkD.neut_ofD
#print axioms LibAccUnitBlkD.six_pos
#print axioms LibAccUnitBlkD.trk_l
#print axioms LibAccUnitBlkD.trk_r
#print axioms LibAccUnitBlkD.unit_of_blocksD

/-
  lib/acc/AccJointZS.lean — T46 shared library, P vs NP cell 5' (round 1270, ladder J6: joint zero sums).
  jzs: among (k+2)(2k+3) vectors of Z_6^k there are disjoint +1 and -1 sets whose signed sum is 0 mod 6 in every
  coordinate and whose signed size is 6 mod 12. Proof: blocks of k+2 consecutive vectors with a mod-2 zero-sum
  subset signed to size 2 mod 4 (AccJzsBlk), block vectors in F_3^(k+1) (signed mod-3 sum, signed size),
  odd_dep on 2k+3 blocks (AccOddDep), and Chinese remainders (AccBlkSum).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccBlkSum
namespace LibAccJointZS
open LibMod (md dv md_lt md_add_mul md_add md_mul_l md_mul_r md_md)
open LibAccCoverB (sumN sum_add)
open LibAccTernPar (sum_congr nz)
open LibAccJzsBlk (pI mI bc flI flI_le bc_lt)

/-- Congruence of sums mod n. -/
theorem md_sum (n : Nat) (hn : 0 < n) (f g : Nat → Nat) : ∀ M : Nat, (∀ C, C < M → md n (f C) = md n (g C)) →
    md n (sumN f M) = md n (sumN g M)
  | 0, _ => rfl
  | M + 1, h => by
    show md n (sumN f M + f M) = md n (sumN g M + g M)
    rw [md_add hn, md_sum n hn f g M (fun C hC => h C (Nat.lt_succ_of_lt hC)), h M (Nat.lt_succ_self M), ← md_add hn]

theorem md_eq (n a b X Y : Nat) (hn : 0 < n) (h : a + n * X = b + n * Y) : md n a = md n b := by
  rw [← md_add_mul hn a X, h, md_add_mul hn]

theorem pm_pt (r2 : Nat → Nat → Nat) (m2 o p : Nat) : pI r2 m2 o p + mI r2 m2 o p = bc r2 m2 o p := by
  show bc r2 m2 o p * (1 - flI r2 m2 o p) + bc r2 m2 o p * flI r2 m2 o p = bc r2 m2 o p
  have hf := flI_le r2 m2 o p
  generalize flI r2 m2 o p = f at hf
  match f, hf with
  | 0, _ => show bc r2 m2 o p * 1 + bc r2 m2 o p * 0 = bc r2 m2 o p; rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  | 1, _ => show bc r2 m2 o p * 0 + bc r2 m2 o p * 1 = bc r2 m2 o p; rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]
  | k + 2, hf => exact absurd (Nat.le_of_succ_le_succ hf) (Nat.not_succ_le_zero k)

/-- Signed selection in one block: sign s = 1 keeps (P, M), s = 2 swaps them, s = 0 drops the block. -/
def GP (s : Nat) (P M : Nat → Nat) (p : Nat) : Nat := cond (Nat.beq s 1) (P p) (cond (Nat.beq s 2) (M p) 0)
def HM (s : Nat) (P M : Nat → Nat) (p : Nat) : Nat := cond (Nat.beq s 1) (M p) (cond (Nat.beq s 2) (P p) 0)

theorem three_pos : 0 < 3 := Nat.zero_lt_succ 2
theorem two_pos : 0 < 2 := Nat.zero_lt_succ 1
theorem four_pos : 0 < 4 := Nat.zero_lt_succ 3

theorem b3 (s : Nat) (hs : s = 0 ∨ s = 1 ∨ s = 2) (P M w : Nat → Nat) (n c : Nat) (hc : md 3 c = 2) :
    md 3 (sumN (fun p => (GP s P M p + c * HM s P M p) * w p) n) = md 3 (s * sumN (fun p => (P p + 2 * M p) * w p) n) := by
  rw [LibAccF3Greedy.sum_mul_l]
  refine md_sum 3 three_pos _ _ n (fun p _ => ?_)
  have ec := LibMod.spec 3 c
  rw [hc] at ec
  generalize LibMod.dv 3 c = q at ec
  rw [ec]
  cases hs with
  | inl h0 =>
    subst h0
    show md 3 ((0 + (3 * q + 2) * 0) * w p) = md 3 (0 * ((P p + 2 * M p) * w p))
    rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_mul]
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      subst h1
      show md 3 ((P p + (3 * q + 2) * M p) * w p) = md 3 (1 * ((P p + 2 * M p) * w p))
      exact md_eq 3 _ _ 0 (q * M p * w p) three_pos (by lib_nat)
    | inr h2 =>
      subst h2
      show md 3 ((M p + (3 * q + 2) * P p) * w p) = md 3 (2 * ((P p + 2 * M p) * w p))
      exact md_eq 3 _ _ (M p * w p) (q * P p * w p + 0) three_pos (by lib_nat)

theorem b2 (s : Nat) (hs : s = 0 ∨ s = 1 ∨ s = 2) (P M w : Nat → Nat) (n c : Nat) (hc : md 2 c = 1) :
    md 2 (sumN (fun p => (GP s P M p + c * HM s P M p) * w p) n) = md 2 (nz s * sumN (fun p => (P p + M p) * w p) n) := by
  rw [LibAccF3Greedy.sum_mul_l]
  refine md_sum 2 two_pos _ _ n (fun p _ => ?_)
  have ec := LibMod.spec 2 c
  rw [hc] at ec
  generalize LibMod.dv 2 c = q at ec
  rw [ec]
  cases hs with
  | inl h0 =>
    subst h0
    show md 2 ((0 + (2 * q + 1) * 0) * w p) = md 2 (0 * ((P p + M p) * w p))
    rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_mul]
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      subst h1
      show md 2 ((P p + (2 * q + 1) * M p) * w p) = md 2 (1 * ((P p + M p) * w p))
      exact md_eq 2 _ _ 0 (q * M p * w p) two_pos (by lib_nat)
    | inr h2 =>
      subst h2
      show md 2 ((M p + (2 * q + 1) * P p) * w p) = md 2 (1 * ((P p + M p) * w p))
      exact md_eq 2 _ _ 0 (q * P p * w p) two_pos (by lib_nat)

theorem b4 (s : Nat) (hs : s = 0 ∨ s = 1 ∨ s = 2) (P M : Nat → Nat) (n : Nat)
    (hpm : md 4 (sumN P n) = md 4 (sumN M n + 2)) :
    md 4 (sumN (fun p => GP s P M p + 11 * HM s P M p) n) = md 4 (nz s * 2) := by
  cases hs with
  | inl h0 =>
    subst h0
    show md 4 (sumN (fun p => 0 + 11 * 0) n) = md 4 0
    exact congrArg (md 4) (z n)
  | inr h12 =>
    cases h12 with
    | inl h1 =>
      subst h1
      show md 4 (sumN (fun p => P p + 11 * M p) n) = md 4 2
      rw [sum_add, ← LibAccF3Greedy.sum_mul_l, md_add four_pos, hpm, ← md_add four_pos]
      exact md_eq 4 _ _ 0 (3 * sumN M n) four_pos (by lib_nat)
    | inr h2 =>
      subst h2
      show md 4 (sumN (fun p => M p + 11 * P p) n) = md 4 2
      rw [sum_add, ← LibAccF3Greedy.sum_mul_l, md_add four_pos, ← md_mul_r four_pos, hpm, md_mul_r four_pos,
        ← md_add four_pos]
      exact md_eq 4 _ _ 0 (3 * sumN M n + 5) four_pos (by lib_nat)
where
  z : ∀ n : Nat, sumN (fun _ => 0 + 11 * 0) n = 0
    | 0 => rfl
    | n + 1 => by show sumN (fun _ => 0 + 11 * 0) n + (0 + 11 * 0) = 0; rw [z n]

theorem gh_le (s : Nat) (P M : Nat → Nat) (p : Nat) (h : P p + M p ≤ 1) : GP s P M p + HM s P M p ≤ 1 := by
  unfold GP HM
  cases Nat.beq s 1
  · cases Nat.beq s 2
    · exact Nat.zero_le 1
    · exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) h
  · exact h

def r2 (x : Nat → Nat → Nat) (i t : Nat) : Nat := md 2 (x i t)
def yv (k : Nat) (x : Nat → Nat → Nat) (i t : Nat) : Nat := cond (Nat.beq t k) 1 (x i t)
def Pb (k : Nat) (x : Nat → Nat → Nat) (C : Nat) : Nat → Nat := pI (r2 x) k ((k + 2) * C)
def Mb (k : Nat) (x : Nat → Nat → Nat) (C : Nat) : Nat → Nat := mI (r2 x) k ((k + 2) * C)
/-- Block vector in F_3^(k+1): signed mod-3 sum of the block, last coordinate the signed size. -/
def U (k : Nat) (x : Nat → Nat → Nat) (C t : Nat) : Nat :=
  md 3 (sumN (fun p => (Pb k x C p + 2 * Mb k x C p) * yv k x ((k + 2) * C + p) t) (k + 2))

theorem zsum : ∀ n : Nat, sumN (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by show sumN (fun _ => 0) n + 0 = 0; rw [zsum n]

theorem yv_lt (k : Nat) (x : Nat → Nat → Nat) (i t : Nat) (ht : t < k) : yv k x i t = x i t := by
  unfold yv; rw [LibAccTypeWiresN.beq_ne (Nat.ne_of_lt ht)]; rfl

theorem yv_k (k : Nat) (x : Nat → Nat → Nat) (i : Nat) : yv k x i k = 1 := by
  unfold yv; rw [LibMod.beq_self]; rfl

theorem k2_pos (k : Nat) : 0 < k + 2 := Nat.zero_lt_succ (k + 1)

/-- **jzs.** Among (k+2)(2k+3) vectors of Z_6^k there are disjoint +1 and -1 sets (pf, qf) whose signed sum is
    0 mod 6 in every coordinate and whose signed size is 6 mod 12. -/
theorem jzs (k : Nat) (x : Nat → Nat → Nat) :
    ∃ pf qf : Nat → Nat, (∀ i, pf i + qf i ≤ 1) ∧
      (∀ t, t < k → md 6 (sumN (fun i => (pf i + 5 * qf i) * x i t) ((k + 2) * (2 * k + 3))) = 0) ∧
      md 12 (sumN (fun i => pf i + 11 * qf i) ((k + 2) * (2 * k + 3))) = 6 := by
  have hN : 2 * (k + 1) < 2 * k + 3 := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (by lib_nat)
  obtain ⟨L, hlen, hall, hdist, hrel⟩ := LibAccOddDep.odd_dep (k + 1) (2 * k + 3) (U k x) hN
  have hs : ∀ C, LibAccListFun.cfL L C = 0 ∨ LibAccListFun.cfL L C = 1 ∨ LibAccListFun.cfL L C = 2 := fun C =>
    LibAccListFun.cf_le (fun z => z = 0 ∨ z = 1 ∨ z = 2) C (Or.inl rfl) L
      (LibAccOddDep.allL_mono (fun _ h => Or.inr h.2) L hall)
  have hlt : LibAccOddDep.AllL (fun y => y.1 < 2 * k + 3) L := LibAccOddDep.allL_mono (fun _ h => h.1) L hall
  have hrelC : ∀ t, t < k + 1 → md 3 (sumN (fun C => LibAccListFun.cfL L C * U k x C t) (2 * k + 3)) = 0 :=
    fun t ht => by rw [← LibAccListFun.sumL_eq (U k x) t (2 * k + 3) L hdist hlt]; exact hrel t ht
  let G : Nat → Nat → Nat := fun C p => GP (LibAccListFun.cfL L C) (Pb k x C) (Mb k x C) p
  let H : Nat → Nat → Nat := fun C p => HM (LibAccListFun.cfL L C) (Pb k x C) (Mb k x C) p
  refine ⟨fun i => G (dv (k + 2) i) (md (k + 2) i), fun i => H (dv (k + 2) i) (md (k + 2) i), fun i => ?_, fun t ht => ?_, ?_⟩
  · refine gh_le _ _ _ _ ?_
    show pI (r2 x) k ((k + 2) * dv (k + 2) i) (md (k + 2) i) + mI (r2 x) k ((k + 2) * dv (k + 2) i) (md (k + 2) i) ≤ 1
    rw [pm_pt]
    exact Nat.le_of_lt_succ (bc_lt _ _ _ _ (md_lt (k2_pos k) i))
  · have ht1 : t < k + 1 := Nat.lt_succ_of_lt ht
    have hblk : sumN (fun i => (G (dv (k + 2) i) (md (k + 2) i) + 5 * H (dv (k + 2) i) (md (k + 2) i)) * x i t) ((k + 2) * (2 * k + 3)) =
        sumN (fun C => sumN (fun p => (G C p + 5 * H C p) * x ((k + 2) * C + p) t) (k + 2)) (2 * k + 3) := by
      rw [LibAccBlkSum.sum_blocks]
      exact sum_congr _ _ _ (fun C _ => sum_congr _ _ _ (fun p hp => by
        show (G (dv (k + 2) ((k + 2) * C + p)) (md (k + 2) ((k + 2) * C + p)) +
          5 * H (dv (k + 2) ((k + 2) * C + p)) (md (k + 2) ((k + 2) * C + p))) * x ((k + 2) * C + p) t = _
        rw [LibAccBlkSum.blk_dv _ _ _ hp, LibAccBlkSum.blk_md _ _ _ hp]))
    show md 6 (sumN (fun i => (G (dv (k + 2) i) (md (k + 2) i) + 5 * H (dv (k + 2) i) (md (k + 2) i)) * x i t) ((k + 2) * (2 * k + 3))) = 0
    rw [hblk]
    refine LibAccBlkSum.crt6 _ ?_ ?_
    · have m2 : ∀ C, C < 2 * k + 3 → md 2 (sumN (fun p => (G C p + 5 * H C p) * x ((k + 2) * C + p) t) (k + 2)) = md 2 0 :=
        fun C _ => by
          refine (b2 (LibAccListFun.cfL L C) (hs C) (Pb k x C) (Mb k x C) (fun p => x ((k + 2) * C + p) t) (k + 2) 5 rfl).trans ?_
          have hin : md 2 (sumN (fun p => (Pb k x C p + Mb k x C p) * x ((k + 2) * C + p) t) (k + 2)) = 0 := by
            refine (md_sum 2 two_pos _ (fun p => bc (r2 x) k ((k + 2) * C) p * LibAccJzsBlk.r2c (r2 x) k ((k + 2) * C + p) t) (k + 2)
              (fun p _ => ?_)).trans (LibAccJzsBlk.bc_sum (r2 x) k ((k + 2) * C) t ht1)
            show md 2 ((pI (r2 x) k ((k + 2) * C) p + mI (r2 x) k ((k + 2) * C) p) * x ((k + 2) * C + p) t) =
              md 2 (bc (r2 x) k ((k + 2) * C) p * cond (Nat.beq t k) 1 (md 2 (x ((k + 2) * C + p) t)))
            rw [pm_pt, LibAccTypeWiresN.beq_ne (Nat.ne_of_lt ht)]
            exact (md_mul_r two_pos _ _).symm
          rw [← md_mul_r two_pos, hin, Nat.mul_zero]
      rw [md_sum 2 two_pos _ (fun _ => 0) _ m2, zsum]; rfl
    · have m3 : ∀ C, C < 2 * k + 3 → md 3 (sumN (fun p => (G C p + 5 * H C p) * x ((k + 2) * C + p) t) (k + 2)) =
          md 3 (LibAccListFun.cfL L C * U k x C t) := fun C _ => by
        refine (b3 (LibAccListFun.cfL L C) (hs C) (Pb k x C) (Mb k x C) (fun p => x ((k + 2) * C + p) t) (k + 2) 5 rfl).trans ?_
        show _ = md 3 (LibAccListFun.cfL L C * md 3 (sumN (fun p => (Pb k x C p + 2 * Mb k x C p) * yv k x ((k + 2) * C + p) t) (k + 2)))
        rw [md_mul_r three_pos]
        exact congrArg (fun z => md 3 (LibAccListFun.cfL L C * z))
          (sum_congr _ _ _ (fun p _ => by rw [yv_lt k x _ t ht]))
      rw [md_sum 3 three_pos _ _ _ m3]
      exact hrelC t ht1
  · have hblk : sumN (fun i => G (dv (k + 2) i) (md (k + 2) i) + 11 * H (dv (k + 2) i) (md (k + 2) i)) ((k + 2) * (2 * k + 3)) =
        sumN (fun C => sumN (fun p => G C p + 11 * H C p) (k + 2)) (2 * k + 3) := by
      rw [LibAccBlkSum.sum_blocks]
      exact sum_congr _ _ _ (fun C _ => sum_congr _ _ _ (fun p hp => by
        show G (dv (k + 2) ((k + 2) * C + p)) (md (k + 2) ((k + 2) * C + p)) +
          11 * H (dv (k + 2) ((k + 2) * C + p)) (md (k + 2) ((k + 2) * C + p)) = _
        rw [LibAccBlkSum.blk_dv _ _ _ hp, LibAccBlkSum.blk_md _ _ _ hp]))
    show md 12 (sumN (fun i => G (dv (k + 2) i) (md (k + 2) i) + 11 * H (dv (k + 2) i) (md (k + 2) i)) ((k + 2) * (2 * k + 3))) = 6
    rw [hblk]
    refine LibAccBlkSum.crt12 _ ?_ ?_
    · have m3 : ∀ C, C < 2 * k + 3 → md 3 (sumN (fun p => G C p + 11 * H C p) (k + 2)) =
          md 3 (LibAccListFun.cfL L C * U k x C k) := fun C _ => by
        rw [sum_congr _ (fun p => (G C p + 11 * H C p) * yv k x ((k + 2) * C + p) k) _ (fun p _ => by rw [yv_k, Nat.mul_one])]
        refine (b3 (LibAccListFun.cfL L C) (hs C) (Pb k x C) (Mb k x C) (fun p => yv k x ((k + 2) * C + p) k) (k + 2) 11 rfl).trans ?_
        show _ = md 3 (LibAccListFun.cfL L C * md 3 (sumN (fun p => (Pb k x C p + 2 * Mb k x C p) * yv k x ((k + 2) * C + p) k) (k + 2)))
        rw [md_mul_r three_pos]
      rw [md_sum 3 three_pos _ _ _ m3]
      exact hrelC k (Nat.lt_succ_self k)
    · have m4 : ∀ C, C < 2 * k + 3 → md 4 (sumN (fun p => G C p + 11 * H C p) (k + 2)) =
          md 4 (2 * (nz (LibAccListFun.cfL L C) * 1)) := fun C _ => by
        refine (b4 (LibAccListFun.cfL L C) (hs C) (Pb k x C) (Mb k x C) (k + 2) (LibAccJzsBlk.blk_sign (r2 x) k ((k + 2) * C))).trans ?_
        exact congrArg (md 4) (by lib_nat)
      rw [md_sum 4 four_pos _ _ _ m4, ← LibAccF3Greedy.sum_mul_l,
        LibAccListFun.len_eq (2 * k + 3) L hdist (LibAccOddDep.allL_mono (fun y h => ⟨h.1, fun e => by
          cases h.2 with
          | inl h1 => rw [h1] at e; exact Nat.noConfusion e
          | inr h2 => rw [h2] at e; exact Nat.noConfusion e⟩) L hall)]
      have e := LibMod.spec 2 L.length
      rw [hlen] at e
      generalize LibMod.dv 2 L.length = q at e
      rw [e]
      exact (md_eq 4 _ 2 0 q four_pos (by lib_nat)).trans rfl

end LibAccJointZS

#print axioms LibAccJointZS.md_sum
#print axioms LibAccJointZS.md_eq
#print axioms LibAccJointZS.pm_pt
#print axioms LibAccJointZS.three_pos
#print axioms LibAccJointZS.two_pos
#print axioms LibAccJointZS.four_pos
#print axioms LibAccJointZS.b3
#print axioms LibAccJointZS.b2
#print axioms LibAccJointZS.b4
#print axioms LibAccJointZS.gh_le
#print axioms LibAccJointZS.zsum
#print axioms LibAccJointZS.yv_lt
#print axioms LibAccJointZS.yv_k
#print axioms LibAccJointZS.k2_pos
#print axioms LibAccJointZS.jzs

/-
  lib/acc/AccSubbotAvg.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 169 (Shrink, sub-step Sh3):
  averaged Subbotovskaya step. If every leaf variable of F lies in the repeat-free list S and F is normal for every
  variable of S, then summing the one-variable count over all i in S and both values c gives
  Σ_{i∈S} Σ_c L(F|x_i=c) + 3·L ≤ 2·|S|·L + 1 (sub_avg): a uniformly random one-variable restriction shrinks
  the expected size to at most L·(1 − 3/(2|S|)) + 1/(2|S|) — the integer form of the p^{3/2} shrinkage step.
    mem_head, mem_tail, sumL_le, sumL_const, sumL_mul, sumL_zero, sum_eL, sub_avg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSubbotPar

namespace LibAccSubbotAvg
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar

theorem mem_head (k : Nat) (T : List Nat) : memB k (k :: T) = true := by
  show (Nat.beq k k || memB k T) = true
  rw [LibAccModFlip.beq_self]
  rfl

theorem mem_tail (i k : Nat) (T : List Nat) (h : memB i T = true) : memB i (k :: T) = true := by
  show (Nat.beq i k || memB i T) = true
  rw [h]
  exact Bool.or_true _

theorem sumL_le (f g : Nat → Nat) : ∀ S : List Nat, (∀ i, memB i S = true → f i ≤ g i) → sumL f S ≤ sumL g S
  | [], _ => Nat.le_refl 0
  | k :: T, h => Nat.add_le_add (h k (mem_head k T)) (sumL_le f g T (fun i hi => h i (mem_tail i k T hi)))

theorem sumL_const (c : Nat) : ∀ S : List Nat, sumL (fun _ => c) S = S.length * c
  | [] => (Nat.zero_mul c).symm
  | k :: T => by
    show c + sumL (fun _ => c) T = (T.length + 1) * c
    rw [sumL_const c T, Nat.succ_mul, Nat.add_comm]

theorem sumL_mul (a : Nat) (f : Nat → Nat) : ∀ S : List Nat, sumL (fun i => a * f i) S = a * sumL f S
  | [] => rfl
  | k :: T => by
    show a * f k + sumL (fun i => a * f i) T = a * (f k + sumL f T)
    rw [sumL_mul a f T, Nat.left_distrib]

theorem sumL_zero (f : Nat → Nat) (hf : ∀ i, f i = 0) : ∀ S : List Nat, sumL f S = 0
  | [] => rfl
  | k :: T => by
    show f k + sumL f T = 0
    rw [hf k, sumL_zero f hf T]

theorem sum_eL (S : List Nat) (hS : nd S) : ∀ F : BF, sumL (fun i => eL i F) S ≤ 1
  | .lit j b => by
    have e : sumL (fun i => eL i (.lit j b)) S = sumL (fun i => li i (.lit j b)) S := rfl
    rw [e]
    match hm : memB j S with
    | true => exact Nat.le_of_eq (sum_lit j b S hS hm)
    | false => rw [sum0 j b S hm]; exact Nat.zero_le 1
  | .and _ _ => Nat.le_trans (Nat.le_of_eq (sumL_zero _ (fun _ => rfl) S)) (Nat.zero_le 1)
  | .or _ _ => Nat.le_trans (Nat.le_of_eq (sumL_zero _ (fun _ => rfl) S)) (Nat.zero_le 1)

/-- **Averaged Subbotovskaya step.** -/
theorem sub_avg (S : List Nat) (hS : nd S) (F : BF) (ho : outVar S F = none)
    (hN : ∀ i, memB i S = true → Normal i F) :
    sumL (fun i => lvR (rs i false F) + lvR (rs i true F)) S + 3 * lv F ≤ 2 * S.length * lv F + 1 := by
  have h1 := sumL_le (fun i => lvR (rs i false F) + lvR (rs i true F) + 3 * li i F)
    (fun i => 2 * lv F + eL i F) S (fun i hi => subbot i F (hN i hi))
  have e1 : sumL (fun i => lvR (rs i false F) + lvR (rs i true F) + 3 * li i F) S =
      sumL (fun i => lvR (rs i false F) + lvR (rs i true F)) S + 3 * lv F := by
    rw [sumL_add (fun i => lvR (rs i false F) + lvR (rs i true F)) (fun i => 3 * li i F) S,
      sumL_mul 3 (fun i => li i F) S, lv_sum S hS F ho]
  have e2 : sumL (fun i => 2 * lv F + eL i F) S = S.length * (2 * lv F) + sumL (fun i => eL i F) S := by
    rw [sumL_add (fun _ => 2 * lv F) (fun i => eL i F) S, sumL_const]
  rw [e1, e2] at h1
  refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_left (sum_eL S hS F) _) (Nat.le_of_eq ?_))
  generalize S.length = n
  generalize lv F = L
  lib_nat

end LibAccSubbotAvg

#print axioms LibAccSubbotAvg.mem_head
#print axioms LibAccSubbotAvg.mem_tail
#print axioms LibAccSubbotAvg.sumL_le
#print axioms LibAccSubbotAvg.sumL_const
#print axioms LibAccSubbotAvg.sumL_mul
#print axioms LibAccSubbotAvg.sumL_zero
#print axioms LibAccSubbotAvg.sum_eL
#print axioms LibAccSubbotAvg.sub_avg

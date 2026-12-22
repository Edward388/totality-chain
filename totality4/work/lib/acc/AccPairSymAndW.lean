/-
  lib/acc/AccPairSymAndW.lean — T46 shared library, P vs NP cell 5' (round 508, literal count form). The number of
  B-bit blocks a literal AND touches is at most its number of literals (touch_le_lits, since an input lies in one
  block, beq_sum); with every AND touching at most F blocks, k*k <= k + F * (total literal count) for SYM_m o AND
  computing fkM B (dep_symandB_lits).
    beq_sum, touch_le_lits, dep_symandB_lits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPairSymAndB
namespace LibAccPairSymAndW
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccHashSum (gsum_swap)
open LibAccHashCnt (ind)
open LibAccHashAvg (gsum_le gsum_mul)
open LibAccPairTouch (anyT)
open LibAccPairCount (pair_countF)
open LibAccPairWire (ind_any)
open LibAccPairWire3 (ind_and2)
open LibAccPairModM (blkM fkM fk_embM)
open LibAccPairSymAnd (touchL CSA)
open LibAccPairSymAndB (pair_symandB)

theorem beq_sum (v : Nat) : ∀ k, gsum (fun b => ind (Nat.beq v b)) k ≤ 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
    show gsum (fun b => ind (Nat.beq v b)) k + ind (Nat.beq v k) ≤ 1
    cases e : Nat.beq v k
    · exact beq_sum v k
    · have hv : v = k := LibMod.beq_true e
      have z : gsum (fun b => ind (Nat.beq v b)) k = 0 :=
        LibAccZsBlk.gsum_zero' _ k (fun b hb => by
          rw [LibAccMod2Affine.beq_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hb (Nat.le_of_eq hv.symm)))]; rfl)
      rw [z]; exact Nat.le_refl 1

theorem touch_le_lits (B n k : Nat) (P Q : Nat → Bool) :
    gsum (fun b => ind (touchL B n P Q b)) k ≤ gsum (fun j => ind (P j || Q j)) n := by
  have s1 : gsum (fun b => ind (touchL B n P Q b)) k ≤
      gsum (fun b => gsum (fun j => ind ((P j || Q j) && blkM B b j)) n) k :=
    gsum_le _ _ k (fun b _ => ind_any _ n)
  rw [gsum_swap (fun b j => ind ((P j || Q j) && blkM B b j)) n k] at s1
  refine Nat.le_trans s1 (gsum_le _ _ n (fun j _ => ?_))
  have e : gsum (fun b => ind ((P j || Q j) && blkM B b j)) k
      = ind (P j || Q j) * gsum (fun b => ind (Nat.beq (dv B j) b)) k := by
    rw [← gsum_mul]
    apply gsum_congr
    intro b _
    exact (ind_and2 _ _).trans (Nat.mul_comm _ _)
  rw [e]
  have h1 := Nat.mul_le_mul_left (ind (P j || Q j)) (beq_sum (dv B j) k)
  rw [Nat.mul_one] at h1
  exact h1

/-- **SYM_m o AND for fkM B in literals.** -/
theorem dep_symandB_lits (m B : Nat) (hpos : 0 < m) (hmB : m ≤ B) (n U k F : Nat) (P Q : Nat → Nat → Bool)
    (cf : Nat → Nat) (T : Nat → Bool) (hC : ∀ x, CSA m n U P Q cf T x = fkM B x k)
    (hF : ∀ u, u < U → gsum (fun b => ind (touchL B n (P u) (Q u) b)) k ≤ F) :
    k * k ≤ k + F * gsum (fun u => gsum (fun j => ind (P u j || Q u j)) n) U := by
  have p := pair_countF k U F (fun u b => touchL B n (P u) (Q u) b) (fun b c hbk hck hne => by
    match Nat.lt_or_ge b c with
    | .inl l => exact pair_symandB m B hpos hmB n U P Q cf T b c (fun y z => (hC _).trans (fk_embM B k b c l hck y z))
    | .inr g =>
      have l : c < b := Nat.lt_of_le_of_ne g (fun e => hne e.symm)
      obtain ⟨u0, hu, h1, h2⟩ := pair_symandB m B hpos hmB n U P Q cf T c b (fun y z => (hC _).trans (fk_embM B k c b l hbk y z))
      exact ⟨u0, hu, h2, h1⟩) hF
  exact Nat.le_trans p (Nat.add_le_add_left (Nat.mul_le_mul_left F (gsum_le _ _ U (fun u _ => touch_le_lits B n k (P u) (Q u)))) k)

end LibAccPairSymAndW

#print axioms LibAccPairSymAndW.beq_sum
#print axioms LibAccPairSymAndW.touch_le_lits
#print axioms LibAccPairSymAndW.dep_symandB_lits

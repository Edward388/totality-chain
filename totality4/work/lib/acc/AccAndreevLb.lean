/-
  lib/acc/AccAndreevLb.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 177 (Shrink, Sh3 amplification):
  Andreev-Subbotovskaya lower bound for block-parity compositions, exact integer form. Let F (all leaves on the
  repeat-free list S, m = |S|) compute a member of Andreev's family whose blocks J each have b live variables, and let X
  bound every formula for a member with one live variable per block. If 2·|J|·(k)_b ≤ (m)_b (each block survives k
  random fixings with probability ≥ 1 − 1/(2|J|)), then NC_k·X ≤ 2·(A_{k,m}·L(F) + B_{k,m}) (andreev_lb), where
  NC_k = 2^k·m!/(m−k)! counts the restriction sequences and A_{k,m}/NC_k = Π (2m′−3)/(2m′) is the p^{3/2} shrinkage.
    kd_sum, half_dead, gc_half, andreev_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAndreevKD

namespace LibAccAndreevLb
open LibAccBitSearch LibAccSubbot LibAccSubbotNf LibAccSubbotPar LibAccSubbotAvg LibAccSubbotIter LibAccAndreevFam
open LibAccAndreevTT LibAccAndreevCount LibAccAndreevKD

theorem kd_sum (blk : Nat → Nat) (J : List Nat) (k b : Nat) (S : List Nat) (hS : nd S)
    (hb : ∀ j, memB j J = true → (blkL blk j S).length = b) :
    sumL (fun j => KD blk j k S) J * ff S.length b ≤ J.length * (NC k S * ff k b) := by
  rw [← sumL_mulR, ← sumL_const]
  refine sumL_le _ _ J (fun j hj => ?_)
  have h := kd_bound blk j k S hS
  rw [hb j hj] at h
  exact h

theorem half_dead (blk : Nat → Nat) (J : List Nat) (k b : Nat) (S : List Nat) (hS : nd S)
    (hb : ∀ j, memB j J = true → (blkL blk j S).length = b) (hpos : 1 ≤ ff S.length b)
    (hdens : 2 * J.length * ff k b ≤ ff S.length b) :
    2 * sumL (fun j => KD blk j k S) J ≤ NC k S := by
  have h := Nat.mul_le_mul_left 2 (kd_sum blk J k b S hS hb)
  have e1 : 2 * (sumL (fun j => KD blk j k S) J * ff S.length b) = ff S.length b * (2 * sumL (fun j => KD blk j k S) J) := by
    generalize sumL (fun j => KD blk j k S) J = a
    generalize ff S.length b = q
    lib_nat
  have e2 : 2 * (J.length * (NC k S * ff k b)) = NC k S * (2 * J.length * ff k b) := by
    generalize J.length = t
    generalize NC k S = n
    generalize ff k b = q
    lib_nat
  rw [e1, e2] at h
  have h3 := Nat.le_trans h (Nat.mul_le_mul_left (NC k S) hdens)
  rw [Nat.mul_comm (NC k S)] at h3
  exact Nat.le_of_mul_le_mul_left h3 hpos

theorem gc_half (n g s : Nat) (h1 : n ≤ g + s) (h2 : 2 * s ≤ n) : n ≤ 2 * g :=
  match Nat.lt_or_ge (2 * g) n with
  | Or.inr hge => hge
  | Or.inl hlt => absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt n)
      (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans (Nat.mul_le_mul_left 2 h1)
        (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.add_le_add_left h2 (2 * g)))))) (Nat.lt_irrefl _)

/-- **Andreev-Subbotovskaya lower bound (integer form).** -/
theorem andreev_lb (f : List Bool → Bool) (blk : Nat → Nat) (J : List Nat) (X : Nat)
    (H : ∀ (R : List Nat) (p : Nat → Bool) (r : Sum Bool BF), nd R → (∀ j, memB j J = true → (blkL blk j R).length = 1) →
      (∀ x, evR x r = gf f blk J R p x) → X ≤ lvR r)
    (k b : Nat) (S : List Nat) (p : Nat → Bool) (F : BF) (hS : nd S) (hk : k + 1 ≤ S.length)
    (ho : outVar S F = none) (hF : ∀ x, ev x F = gf f blk J S p x)
    (hb : ∀ j, memB j J = true → (blkL blk j S).length = b) (hpos : 1 ≤ ff S.length b)
    (hdens : 2 * J.length * ff k b ≤ ff S.length b) :
    NC k S * X ≤ 2 * (A k S.length * lv F + B k S.length) := by
  have hg := gc_half _ _ _ (gc_kd blk J k S) (half_dead blk J k b S hS hb hpos hdens)
  have ht := tt_ge f blk J X H k S p (.inr F) hS hF
  have hu := tt_bound k S (.inr F) hS hk ho
  refine Nat.le_trans (Nat.mul_le_mul_right X hg) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left 2 (Nat.le_trans ht hu)))
  generalize GC blk J k S = g
  lib_nat

end LibAccAndreevLb

#print axioms LibAccAndreevLb.kd_sum
#print axioms LibAccAndreevLb.half_dead
#print axioms LibAccAndreevLb.gc_half
#print axioms LibAccAndreevLb.andreev_lb

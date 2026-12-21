/-
  lib/acc/AccAndHalf.lean — T46 shared library, P vs NP cell 4 (A3-EW): counting for verifiers that AND independent
  blocks of randomness. On pairs (x, y) from xs × ys, a test that needs a block test b on y is true at most
  |xs| · #b times (cnt_and_r), and one that needs a on x at most #a · |ys| times (cnt_and_l). So if one block accepts at
  most half of its seeds, the whole conjunction accepts at most half of all pairs (and_half_r, and_half_l), whatever the
  other block does. The constant sum sumN_const and the indicator sum sumN_ind are proved on the way.
    sumN_const, sumN_ind, cnt_and_r, cnt_and_l, and_half_r, and_half_l
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLineDecode

namespace LibAccAndHalf
open LibAccMajVote LibAccMarkov

section
variable {X Y : Type}

theorem sumN_const (k : Nat) : ∀ zs : List X, sumN (fun _ => k) zs = zs.length * k
  | [] => (Nat.zero_mul _).symm
  | z :: zs => by
    show k + sumN (fun _ => k) zs = (zs.length + 1) * k
    rw [sumN_const k zs, Nat.succ_mul, Nat.add_comm]

theorem sumN_ind (a : X → Bool) (k : Nat) : ∀ xs : List X, sumN (fun x => ind (a x) * k) xs = cntB a xs * k
  | [] => (Nat.zero_mul _).symm
  | x :: xs => by
    show ind (a x) * k + sumN (fun x => ind (a x) * k) xs = (ind (a x) + cntB a xs) * k
    rw [sumN_ind a k xs]
    generalize ind (a x) = u; generalize cntB a xs = v; lib_nat

theorem and_false' (b : Bool) : (b && false) = false := by cases b <;> rfl

theorem cnt_and_r (c : X × Y → Bool) (b : Y → Bool) (ys : List Y) (xs : List X) :
    cntB (fun p => c p && b p.2) (pairsL ys xs) ≤ xs.length * cntB b ys := by
  rw [cnt_pairs, ← sumN_const (cntB b ys) xs]
  apply sumN_mono
  intro x
  apply cnt_mono
  intro y hy
  exact LibAccLineDecode.and_r hy

theorem cnt_and_l (c : X × Y → Bool) (a : X → Bool) (ys : List Y) (xs : List X) :
    cntB (fun p => c p && a p.1) (pairsL ys xs) ≤ cntB a xs * ys.length := by
  rw [cnt_pairs, ← sumN_ind a ys.length xs]
  apply sumN_mono
  intro x
  cases h : a x with
  | true =>
    show cntB (fun y => c (x, y) && a x) ys ≤ 1 * ys.length
    rw [Nat.one_mul]; exact cnt_le _ ys
  | false =>
    show cntB (fun y => c (x, y) && a x) ys ≤ 0 * ys.length
    rw [Nat.zero_mul]
    have e := cnt_mono (fun y => c (x, y) && a x) (fun _ => false) (fun y hy => by
      have hy' : (c (x, y) && a x) = true := hy
      rw [h, and_false'] at hy'
      exact hy') ys
    rw [LibAccLineDecode.cnt_false] at e
    exact e

/-- **One half-rejecting block makes the conjunction half-rejecting (second block).** -/
theorem and_half_r (c : X × Y → Bool) (b : Y → Bool) (ys : List Y) (xs : List X) (hb : 2 * cntB b ys ≤ ys.length) :
    2 * cntB (fun p => c p && b p.2) (pairsL ys xs) ≤ (pairsL ys xs).length := by
  rw [len_pairsL]
  have h1 := Nat.mul_le_mul (Nat.le_refl 2) (cnt_and_r c b ys xs)
  have e : 2 * (xs.length * cntB b ys) = xs.length * (2 * cntB b ys) := by
    generalize xs.length = u; generalize cntB b ys = v; lib_nat
  rw [e] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.le_refl _) hb)

/-- **One half-rejecting block makes the conjunction half-rejecting (first block).** -/
theorem and_half_l (c : X × Y → Bool) (a : X → Bool) (ys : List Y) (xs : List X) (ha : 2 * cntB a xs ≤ xs.length) :
    2 * cntB (fun p => c p && a p.1) (pairsL ys xs) ≤ (pairsL ys xs).length := by
  rw [len_pairsL]
  have h1 := Nat.mul_le_mul (Nat.le_refl 2) (cnt_and_l c a ys xs)
  have e : 2 * (cntB a xs * ys.length) = (2 * cntB a xs) * ys.length := by
    generalize ys.length = u; generalize cntB a xs = v; lib_nat
  rw [e] at h1
  exact Nat.le_trans h1 (Nat.mul_le_mul ha (Nat.le_refl _))

end

end LibAccAndHalf

#print axioms LibAccAndHalf.sumN_const
#print axioms LibAccAndHalf.sumN_ind
#print axioms LibAccAndHalf.and_false'
#print axioms LibAccAndHalf.cnt_and_r
#print axioms LibAccAndHalf.cnt_and_l
#print axioms LibAccAndHalf.and_half_r
#print axioms LibAccAndHalf.and_half_l

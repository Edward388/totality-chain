/-
  hodge/QAbs.lean — the absolute value of the chain's rationals against the order cone ratPos (tools for the
  IsSmooth clause of HC-T1c-d): |x| ≥ 0, |x|² = x², and |x| ≤ δ ⇒ x² ≤ δ².
    abs_nn, abs_sq, sq_split, sq_le
  Lean 4 core plus hodge/QLe. Proofs by hand.
-/
import hodge.QLe

namespace QAbs
open LibRat LibInt Open.RQ QLe

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- |x| ≥ 0. -/
theorem abs_nn (x : Q) : ratPos.nn (absQ x) := by
  cases x with
  | mk num den dp red =>
    cases num with
    | ofNat n => exact ⟨n, rfl⟩
    | negSucc n =>
      show NN (normQ (-(Int.negSucc n)) den dp)
      exact nn_normQ dp ⟨n + 1, rfl⟩

theorem neg_sq (x : Q) : M (N x) (N x) = M x x := by
  lib_ring

/-- |x|·|x| = x·x. -/
theorem abs_sq (x : Q) : mulQ (absQ x) (absQ x) = mulQ x x := by
  cases x with
  | mk num den dp red =>
    cases num with
    | ofNat n => rfl
    | negSucc n => exact neg_sq ⟨Int.negSucc n, den, dp, red⟩

/-- δ² − a² = (δ − a)((δ − a) + a + a). -/
theorem sq_split (a d : Q) : A (M d d) (N (M a a)) = M (A d (N a)) (A (A (A d (N a)) a) a) := by
  lib_ring

/-- **|x| ≤ δ ⇒ x² ≤ δ²** (as ratPos.nn (δ² − x²)). -/
theorem sq_le (x d : Q) (h : leQ (absQ x) d) : ratPos.nn (subQ (mulQ d d) (mulQ x x)) := by
  have hd : ratPos.nn (subQ d (absQ x)) := nn_sub_of_le h
  have ha := abs_nn x
  rw [← abs_sq x]
  show ratPos.nn (A (M d d) (N (M (absQ x) (absQ x))))
  rw [sq_split (absQ x) d]
  exact ratPos.nn_mul _ _ hd (ratPos.nn_add _ _ (ratPos.nn_add _ _ hd ha) ha)

theorem pos_ofNat (k : Nat) : (0 : Int) < Int.ofNat (k + 1) := by
  show Int.NonNeg (Int.ofNat (k + 1) - (0 + 1))
  have e : Int.ofNat (k + 1) - (0 + 1) = Int.ofNat k := by
    show Int.ofNat k + 1 - (0 + 1) = Int.ofNat k
    lib_int
  rw [e]
  exact Int.NonNeg.mk k

/-- A nonnegative nonzero rational is positive. -/
theorem pos_of (x : Q) (hn : ratPos.nn x) (hz : x ≠ zeroQ) : PosQ x := by
  obtain ⟨n, hn⟩ := hn
  cases n with
  | zero => exact (hz (zero_eq x hn)).elim
  | succ k =>
    show (0 : Int) < x.num
    rw [hn]
    exact pos_ofNat k

/-- A positive rational is not zero. -/
theorem ne_of_pos (x : Q) (h : PosQ x) : x ≠ zeroQ := fun hx => by
  have h' : (0 : Int) < x.num := h
  rw [hx] at h'
  have e0 : zeroQ.num = 0 := rfl
  rw [e0] at h'
  exact absurd h' (by intro h3; cases h3)

end QAbs

#print axioms QAbs.abs_nn
#print axioms QAbs.neg_sq
#print axioms QAbs.abs_sq
#print axioms QAbs.sq_split
#print axioms QAbs.sq_le
#print axioms QAbs.pos_ofNat
#print axioms QAbs.pos_of
#print axioms QAbs.ne_of_pos

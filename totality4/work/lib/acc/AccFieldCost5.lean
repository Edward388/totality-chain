/-
  lib/acc/AccFieldCost5.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 field-build count F5: the
  Frobenius-fixed subfield step fixD and the whole field ffD in the counted model (field operation and comparison cost 1).
    fixCnt G n l     the cost of filtering l by x^((p1+1)^n) = x with repeated multiplication (pwC, one per product)
    fixCnt_eq        fixCnt G n l = |l|·((p1 + 1)^n + 1)
    ffCost k hp f    degCost of the tower degD (baseD k) f f plus fixCnt on its elements
    ffCost_le        under a uniform step bound X: ffCost ≤ f·(X + 1) + |els|·((p1 + 1)^f + 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost4

namespace LibAccFieldCost5
open LibKumTower LibAccFieldTowerD LibAccSatCostB22 LibAccFieldCost4

/-- the counted Frobenius filter. -/
def fixCnt {R : Type} (G : FFData R) (n : Nat) : List R → Nat
  | [] => 0
  | x :: l => (pwC G.K 1 x ((G.p1 + 1) ^ n)).2 + 1 + fixCnt G n l

/-- **The filter cost.** -/
theorem fixCnt_eq {R : Type} (G : FFData R) (n : Nat) : ∀ l : List R, fixCnt G n l = l.length * ((G.p1 + 1) ^ n + 1)
  | [] => (Nat.zero_mul _).symm
  | x :: l => by
    show (pwC G.K 1 x ((G.p1 + 1) ^ n)).2 + 1 + fixCnt G n l = (l.length + 1) * ((G.p1 + 1) ^ n + 1)
    rw [pwC_cnt, Nat.mul_one, fixCnt_eq G n l, Nat.succ_mul]
    exact Nat.add_comm _ _

/-- the counted field of size (k + 1)^f. -/
def ffCost (k : Nat) (hp : LibZp.Prime1 k) (f : Nat) : Nat :=
  degCost (baseD k hp).2 f f + fixCnt (degD (baseD k hp).2 f f).2 f (degD (baseD k hp).2 f f).2.els

/-- **The field cost under a uniform step bound.** -/
theorem ffCost_le (k : Nat) (hp : LibZp.Prime1 k) (f X : Nat)
    (hX : ∀ B m n, stepCost (degD (baseD k hp).2 B m).2 (LibAccFactorD.lpk n + 1) ≤ X) :
    ffCost k hp f ≤ f * (X + 1) +
      (degD (baseD k hp).2 f f).2.els.length * (((degD (baseD k hp).2 f f).2.p1 + 1) ^ f + 1) := by
  unfold ffCost
  rw [fixCnt_eq]
  exact Nat.add_le_add_right (degCost_le (baseD k hp).2 X hX f f) _

end LibAccFieldCost5

#print axioms LibAccFieldCost5.fixCnt_eq
#print axioms LibAccFieldCost5.ffCost_le

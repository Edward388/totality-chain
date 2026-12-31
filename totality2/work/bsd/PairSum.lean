/-
  bsd/PairSum.lean — BSD goal BB-1i-1 (the pairing identity for an involution of Z/p): for an involution tau of
  Z/p (tau (tau x) = x) and an integer function h with h (tau x) = h x that vanishes at the fixed points of tau,
      sum_x h x = 2 sum_x h x [x < tau x]                                                     (pair_sum)
  where [x < y] compares the representatives 0 .. p - 1. Each term splits as h x [x < tau x] + h x [tau x < x] (at a
  fixed point h vanishes), and the second half is the first reindexed by tau itself (lib/LegSum.reindex_bij). Used
  twice (x -> -x, then a representative of 1/x) it shows that a set closed under x -> -x and x -> 1/x with no fixed
  points has a size divisible by 4: the counting step of a_p(E32) = p + 1 mod 8.
    ltI          the indicator [x < y] as an integer
    blt_ff       Nat.blt a b = false and Nat.blt b a = false give a = b
    tri          v = v [x < y] + v [y < x] when x = y forces v = 0
    pair_sum     the identity
  Lean 4 core plus lib/LegSum, lib/SqrtCount, lib/BoolNat, lib/DetAlt. Proofs by hand.
-/
import lib.LegSum
import lib.SqrtCount
import lib.BoolNat
import lib.DetAlt

namespace PairSum
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLegSum LibSqrt LibBoolNat

/-- The indicator [x < y] of the representatives, as an integer. -/
def ltI {n : Nat} (x y : ZN n) : Int := cond (Nat.blt x.val y.val) 1 0

/-- Two false comparisons give equal numbers. -/
theorem blt_ff {a b : Nat} (h1 : Nat.blt a b = false) (h2 : Nat.blt b a = false) : a = b := by
  have l1 : b ≤ a := match Nat.lt_or_ge a b with
    | Or.inl h => absurd ((LibDetAlt.blt_true h).symm.trans h1) (fun e => Bool.noConfusion e)
    | Or.inr h => h
  have l2 : a ≤ b := match Nat.lt_or_ge b a with
    | Or.inl h => absurd ((LibDetAlt.blt_true h).symm.trans h2) (fun e => Bool.noConfusion e)
    | Or.inr h => h
  exact Nat.le_antisymm l2 l1

/-- **v = v [x < y] + v [y < x]** when x = y forces v = 0. -/
theorem tri {n : Nat} (x y : ZN n) (v : Int) (hv : x = y → v = 0) :
    v = ZK.add (ZK.mul v (ltI x y)) (ZK.mul v (ltI y x)) := by
  unfold ltI
  cases e1 : Nat.blt x.val y.val with
  | true =>
    cases e2 : Nat.blt y.val x.val with
    | true => exact absurd (Nat.lt_trans (blt_lt e1) (blt_lt e2)) (Nat.lt_irrefl _)
    | false => show v = v * 1 + v * 0; lib_int
  | false =>
    cases e2 : Nat.blt y.val x.val with
    | true => show v = v * 0 + v * 1; lib_int
    | false =>
      have e : x = y := LibMod.ext n (blt_ff e1 e2)
      rw [hv e]
      rfl

/-- **The pairing identity.** -/
theorem pair_sum (m : Nat) (tau : ZN (k m) → ZN (k m)) (htau : ∀ x, tau (tau x) = x) (h : ZN (k m) → Int)
    (hinv : ∀ x, h (tau x) = h x) (hfix : ∀ x, x = tau x → h x = 0) :
    sum ZK h (allZN m) = ZK.add (sum ZK (fun x => ZK.mul (h x) (ltI x (tau x))) (allZN m))
      (sum ZK (fun x => ZK.mul (h x) (ltI x (tau x))) (allZN m)) := by
  have pt : ∀ x, h x = ZK.add (ZK.mul (h x) (ltI x (tau x))) (ZK.mul (h (tau x)) (ltI (tau x) (tau (tau x)))) := by
    intro x
    rw [htau x, hinv x]
    exact tri x (tau x) (h x) (hfix x)
  rw [sum_ext ZK _ _ pt (allZN m), sum_add ZK _ _ (allZN m)]
  rw [reindex_bij ZK (allZN m) (onehot_allZN m ZK) tau tau htau htau (fun y => ZK.mul (h y) (ltI y (tau y)))]

end PairSum

#print axioms PairSum.ltI
#print axioms PairSum.blt_ff
#print axioms PairSum.tri
#print axioms PairSum.pair_sum

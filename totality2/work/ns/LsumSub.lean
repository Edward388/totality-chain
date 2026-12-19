/-
  ns/LsumSub.lean — T37 goal G795cnB-S3a (sums over a duplicate-free sub-collection): for f >= 0, a duplicate-free
  list l whose members lie in L has lsumK f l <= lsumK f L. With the injectivity of k -> k - p this bounds the shifted
  sums sum_{k in box} g(k - p) by sum_{q in box} g(q) for g supported in the box, the reindexing step of the
  convolution (l^1) bound of the nonlinearity.
    lsum_nn      sum of nonnegative terms is nonnegative
    lsum_rem     lsumK f L = f x + lsumK f (rem x L) for x in L
    lsum_sub_le  the statement
  Lean 4 core plus ns/FlatV, ns/NodupLen. Proofs by hand.
-/
import ns.FlatV
import ns.NodupLen

namespace LsumSub
open LibRat LibRing GalerkinQ FlatV NodupLen

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **A sum of nonnegative terms is nonnegative.** -/
theorem lsum_nn (f : K3 → Q) (hf : ∀ k, ratPos.nn (f k)) : ∀ L : List K3, ratPos.nn (lsumK f L)
  | [] => ratPos.nn_zero
  | k :: ks => ratPos.nn_add _ _ (hf k) (lsum_nn f hf ks)

/-- **Removing one occurrence.** -/
theorem lsum_rem (f : K3 → Q) (x : K3) : ∀ L : List K3, x ∈ L → lsumK f L = A (f x) (lsumK f (rem x L))
  | [], h => nomatch h
  | y :: ys, h => by
    show A (f y) (lsumK f ys) = A (f x) (lsumK f (if y = x then ys else y :: rem x ys))
    by_cases e : y = x
    · rw [ite_eq_left e, e]
    · rw [ite_eq_right e]
      have hx : x ∈ ys := by
        cases h with
        | head => exact absurd rfl e
        | tail _ h' => exact h'
      show A (f y) (lsumK f ys) = A (f x) (A (f y) (lsumK f (rem x ys)))
      rw [lsum_rem f x ys hx]
      generalize f x = a
      generalize f y = b
      generalize lsumK f (rem x ys) = c
      lib_ring

/-- **A duplicate-free sub-collection has the smaller sum.** -/
theorem lsum_sub_le (f : K3 → Q) (hf : ∀ k, ratPos.nn (f k)) : ∀ (l L : List K3),
    List.Pairwise (fun a b => a ≠ b) l → (∀ x, x ∈ l → x ∈ L) →
    ratPos.nn (A (lsumK f L) (N (lsumK f l)))
  | [], L, _, _ => nn_eq _ (lsumK f L) (by generalize lsumK f L = c; show A c (N ratR.zero) = c; lib_ring)
      (lsum_nn f hf L)
  | x :: xs, L, hp, hs => by
    cases hp with
    | cons hx hxs =>
      have hxL : x ∈ L := hs x (List.Mem.head _)
      have sub : ∀ y, y ∈ xs → y ∈ rem x L := fun y hy =>
        mem_rem x L y (hs y (List.Mem.tail _ hy)) (fun e => hx y hy e.symm)
      have ih := lsum_sub_le f hf xs (rem x L) hxs sub
      show ratPos.nn (A (lsumK f L) (N (A (f x) (lsumK f xs))))
      rw [lsum_rem f x L hxL]
      exact nn_eq _ _ (by
        generalize f x = a
        generalize lsumK f (rem x L) = b
        generalize lsumK f xs = c
        lib_ring) ih

end LsumSub

#print axioms LsumSub.nn_eq
#print axioms LsumSub.lsum_nn
#print axioms LsumSub.lsum_rem
#print axioms LsumSub.lsum_sub_le

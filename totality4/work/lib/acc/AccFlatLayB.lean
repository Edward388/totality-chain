/-
  lib/acc/AccFlatLayB.lean — T46 shared library (P vs NP cell 5' round 1723, wires_to_gates step (ii), block layer).
  Block supports: supB B R w i b is true when gate i has a nonzero weight on some input of block b (inputs B b + j,
  j < B). Feeding the block supports of a layer to the greedy free set of LibAccSmallLayer (chosenL), every gate meets
  the chosen free blocks in at most one block (flat_layerB); with LibAccFlatBlk.flat_blk each gate is then a function
  of one block once the other blocks are fixed.
    orN_true, supB, supLB, memF_supB, supB_true, flat_layerB
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFlatBlk

namespace LibAccFlatLayB
set_option autoImplicit false
open LibMod (md dv)
open LibAccW5Reach (orN)
open LibAccSmallLayer (MemF chosenL indep)
open LibAccFlatGate (sup sup_true memB mem_of_memB)

theorem orN_true (f : Nat → Bool) (j : Nat) (hf : f j = true) : ∀ k, j < k → orN f k = true
  | 0, h => absurd h (Nat.not_lt_zero j)
  | k + 1, h => by
    show (orN f k || f k) = true
    cases Nat.lt_or_ge j k with
    | inl hl => rw [orN_true f j hf k hl]; rfl
    | inr hg =>
      have : j = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [← this, hf]; cases orN f j <;> rfl

/-- the block support of gate i: block b holds an input with a nonzero weight. -/
def supB (B R : Nat) (w : Nat → Nat → Nat) (i : Nat) : Nat → Bool := fun b => orN (fun j => sup R w i (B * b + j)) B

def supLB (B R : Nat) (w : Nat → Nat → Nat) : Nat → List (Nat → Bool)
  | 0 => []
  | K + 1 => supB B R w K :: supLB B R w K

theorem memF_supB (B R : Nat) (w : Nat → Nat → Nat) (i : Nat) : ∀ K, i < K → MemF (supB B R w i) (supLB B R w K)
  | 0, h => absurd h (Nat.not_lt_zero i)
  | K + 1, h => by
    cases Nat.lt_or_ge i K with
    | inl hl => exact Or.inr (memF_supB B R w i K hl)
    | inr hge =>
      have : i = K := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [this]; exact Or.inl rfl

theorem supB_true (B R : Nat) (hB : 0 < B) (w : Nat → Nat → Nat) (i t : Nat) (ht : t < R) (h0 : w i t ≠ 0) :
    supB B R w i (dv B t) = true :=
  orN_true _ (md B t) (by
    show sup R w i (B * dv B t + md B t) = true
    rw [← LibMod.spec B t]; exact sup_true R w i t ht h0) B (LibMod.md_lt hB t)

/-- **every gate meets the chosen free blocks in at most one block.** -/
theorem flat_layerB (B R : Nat) (hB : 0 < B) (w : Nat → Nat → Nat) (K n T i : Nat) (hi : i < K) (t1 t2 : Nat)
    (h1 : t1 < R) (h2 : t2 < R) (w1 : w i t1 ≠ 0) (w2 : w i t2 ≠ 0)
    (f1 : memB (dv B t1) (chosenL (supLB B R w K) n T n) = true)
    (f2 : memB (dv B t2) (chosenL (supLB B R w K) n T n) = true) :
    dv B t1 = dv B t2 :=
  indep (supLB B R w K) n T (supB B R w i) (memF_supB B R w i K hi) (dv B t1) (dv B t2)
    (mem_of_memB _ _ f1) (mem_of_memB _ _ f2)
    (supB_true B R hB w i t1 h1 w1) (supB_true B R hB w i t2 h2 w2)

end LibAccFlatLayB

#print axioms LibAccFlatLayB.orN_true
#print axioms LibAccFlatLayB.memF_supB
#print axioms LibAccFlatLayB.supB_true
#print axioms LibAccFlatLayB.flat_layerB

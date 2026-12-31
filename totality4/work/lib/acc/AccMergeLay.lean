/-
  lib/acc/AccMergeLay.lean — T46 shared library (P vs NP cell 5' round 1725, wires_to_gates, one upper layer).
  Upper layers read gates, not input bits. LibAccFlatGate.flat_layer applies verbatim to predecessor gates (R = the
  number of gates below): with the greedy free set C of the layer's supports, every upper gate meets at most one free
  gate below. Combined with LibAccMergeGate.merge_gate: once the gates below outside C are fixed (values v'),
  each upper gate is either constant (merge_none: no free predecessor in its support) or the fused gate
  h2 (c + w * h1) of the single free predecessor u (merge_layer), an ACC gate of the same modulus (merge_acc).
    merge_layer, merge_none
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMergeGate

namespace LibAccMergeLay
set_option autoImplicit false
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5SplitG (layG)
open LibAccSmallLayer (chosenL)
open LibAccFlatGate (supL memB flat_layer)

/-- **merge_layer**: an upper gate with a free predecessor u is the fused gate of u. -/
theorem merge_layer (R K n T : Nat) (w2 h2 : Nat → Nat → Nat) (i : Nat) (hi : i < K) (u : Nat) (hu : u < R)
    (wu : w2 i u ≠ 0) (fu : memB u (chosenL (supL R w2 K) n T n) = true)
    (v v' : Nat → Nat) (s : Nat) (h1u : Nat → Nat) (hvu : v u = h1u s)
    (hoff : ∀ t, t < R → memB t (chosenL (supL R w2 K) n T n) = false → v t = v' t) :
    layG R w2 h2 v i =
      h2 i (gsum (fun t => cond (memB t (chosenL (supL R w2 K) n T n)) 0 (w2 i t * v' t)) R + w2 i u * h1u s) :=
  LibAccMergeGate.merge_gate R w2 h2 i u hu (fun t => memB t (chosenL (supL R w2 K) n T n)) v v' s h1u hvu
    (fun t ht h0 ft => flat_layer R w2 K n T i hi t u ht hu h0 wu ft fu) fu hoff

/-- **merge_none**: an upper gate with no free predecessor in its support is a constant. -/
theorem merge_none (R : Nat) (w2 h2 : Nat → Nat → Nat) (i : Nat) (fr : Nat → Bool) (v v' : Nat → Nat)
    (hnone : ∀ t, t < R → w2 i t ≠ 0 → fr t = false)
    (hoff : ∀ t, t < R → fr t = false → v t = v' t) :
    layG R w2 h2 v i = h2 i (gsum (fun t => w2 i t * v' t) R) := by
  show h2 i (gsum (fun t => w2 i t * v t) R) = _
  have e : ∀ t, t < R → w2 i t * v t = w2 i t * v' t := by
    intro t ht
    cases Nat.decEq (w2 i t) 0 with
    | isTrue h0 => rw [h0, Nat.zero_mul, Nat.zero_mul]
    | isFalse h0 => rw [hoff t ht (hnone t ht h0)]
  rw [gsum_congr _ _ R e]

end LibAccMergeLay

#print axioms LibAccMergeLay.merge_layer
#print axioms LibAccMergeLay.merge_none

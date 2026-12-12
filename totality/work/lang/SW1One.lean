/-
  lang/SW1One — T51 / G4 (b1) at all n, (sw1a) the case g = 1: **M = O(1, h) + O(0, n) is j-stable as soon as
  n | N h + 1**: explicit witnesses c = −h̄, e = t (N h + 1 = n t), c′ = −n, f = h for
    j(1, h) = c (1, h) + e (0, n),   j(0, n) = c′ (1, h) + f (0, n)   (in the witness form of JStabRel / JStabAsm).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.JStabRel

namespace SW1One

open Euc11 (en cj)

local notation "𝕆" => Ring11.ring11 LibInt.intR

/-- **the four witness equations for g = 1, k = n.** -/
theorem witnesses (h : Int × Int) (n t : Int) (ht : h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2) + 1 = n * t) :
    (𝕆).neg (cj h) = (𝕆).mul ((𝕆).neg (cj h)) (1, 0) ∧
    cj (1, 0) = (𝕆).add ((𝕆).mul ((𝕆).neg (cj h)) h) ((𝕆).mul (t, 0) (n, 0)) ∧
    (𝕆).neg (cj (n, 0)) = (𝕆).mul (-n, 0) (1, 0) ∧
    (𝕆).zero = (𝕆).add ((𝕆).mul (-n, 0) h) ((𝕆).mul h (n, 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Prod.ext (show -((h.1) + (h.2)) = (-((h.1) + (h.2))) * (1) + -(((-(-(h.2))) * (0) + (-(-(h.2))) * (0)) + (-(-(h.2))) * (0)) by lib_int) (show -(-(h.2)) = ((-((h.1) + (h.2))) * (0) + (-(-(h.2))) * (1)) + (-(-(h.2))) * (0) by lib_int)
  · have ht' : h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2) + 1 = t * n := ht.trans (by lib_int)
    have hA : (1) + (0) = ((-((h.1) + (h.2))) * (h.1) + -(((-(-(h.2))) * (h.2) + (-(-(h.2))) * (h.2)) + (-(-(h.2))) * (h.2))) + ((t) * (n) + -(((0) * (0) + (0) * (0)) + (0) * (0))) :=
      calc (1 : Int) + 0 = (h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2) + 1) - (h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2)) := by lib_int
        _ = t * n - (h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2)) := by rw [ht']
        _ = ((-((h.1) + (h.2))) * (h.1) + -(((-(-(h.2))) * (h.2) + (-(-(h.2))) * (h.2)) + (-(-(h.2))) * (h.2))) + ((t) * (n) + -(((0) * (0) + (0) * (0)) + (0) * (0))) := by lib_int
    exact Prod.ext hA
      (show -(0) = (((-((h.1) + (h.2))) * (h.2) + (-(-(h.2))) * (h.1)) + (-(-(h.2))) * (h.2)) + (((t) * (0) + (0) * (n)) + (0) * (0)) by lib_int)
  · exact Prod.ext (show -((n) + (0)) = (-n) * (1) + -(((0) * (0) + (0) * (0)) + (0) * (0)) by lib_int) (show -(-(0)) = ((-n) * (0) + (0) * (1)) + (0) * (0) by lib_int)
  · exact Prod.ext (show 0 = ((-n) * (h.1) + -(((0) * (h.2) + (0) * (h.2)) + (0) * (h.2))) + ((h.1) * (n) + -(((h.2) * (0) + (h.2) * (0)) + (h.2) * (0))) by lib_int) (show 0 = (((-n) * (h.2) + (0) * (h.1)) + (0) * (h.2)) + (((h.1) * (0) + (h.2) * (n)) + (h.2) * (0)) by lib_int)

/-- **conversely, w1b with g = 1, k = (n, 0), n ≥ 1 forces n | N h + 1.** -/
theorem necessary (h e : Int × Int) (n : Int)
    (w1b : cj (1, 0) = (𝕆).add ((𝕆).mul ((𝕆).neg (cj h)) h) ((𝕆).mul e (n, 0))) :
    h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2) + 1 = n * e.1 := by
  have t : (cj ((1 : Int), (0 : Int))).1 = ((𝕆).add ((𝕆).mul ((𝕆).neg (cj h)) h) ((𝕆).mul e (n, 0))).1 := congrArg Prod.fst w1b
  have t' : (1 : Int) + 0 = (-((h.1) + (h.2))) * (h.1) + -(((-(-(h.2))) * (h.2) + (-(-(h.2))) * (h.2)) + (-(-(h.2))) * (h.2)) + ((e.1) * (n) + -(((e.2) * (0) + (e.2) * (0)) + (e.2) * (0))) := t
  calc h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2) + 1
      = (h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2)) + ((1 : Int) + 0) := by lib_int
    _ = (h.1 * h.1 + h.1 * h.2 + 3 * (h.2 * h.2)) + ((-((h.1) + (h.2))) * (h.1) + -(((-(-(h.2))) * (h.2) + (-(-(h.2))) * (h.2)) + (-(-(h.2))) * (h.2)) + ((e.1) * (n) + -(((e.2) * (0) + (e.2) * (0)) + (e.2) * (0)))) := by rw [t']
    _ = n * e.1 := by lib_int

end SW1One

#print axioms SW1One.witnesses
#print axioms SW1One.necessary

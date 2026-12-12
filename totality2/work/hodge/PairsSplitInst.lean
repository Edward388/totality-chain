/-
  hodge/PairsSplitInst.lean — T41 cycle 1365 (goal G526b, finite path, Kamiak): the 2 + 4 split for the odd primes
  p = 17, 19, 23, 29, from the three-pairs certificates (Pairs6.p17, p19, Pairs6b.p23, Pairs6c.p29) through
  PairsSplit.split24_of_pairs: every balanced length-6 character c ∈ sexts p with entries in (0, p) contains a
  complementary pair whose removal leaves a balanced length-4 character. With Split24 (m ≤ 13): every odd prime p ≤ 29.

  The certificates are moved to PairsSplit.badP through PairsSplitBridge.badP_eq and Pairs6Bridge.badP_eq (the direct
  definitional check hit the recursion limit).

  Lean 4 core plus hodge/PairsSplit, hodge/Pairs6, hodge/Pairs6b, hodge/Pairs6c, hodge/Pairs6Bridge,
  hodge/PairsSplitBridge.
-/
import hodge.PairsSplit
import hodge.Pairs6
import hodge.Pairs6b
import hodge.Pairs6c
import hodge.Pairs6Bridge
import hodge.PairsSplitBridge

namespace PairsSplitInst
open Indecomp Len6Decomp Split24 PairsSplit

theorem bad_of (m : Nat) (h : Pairs6.badP m = []) : PairsSplit.badP m = [] := by
  rw [PairsSplitBridge.badP_eq, ← Pairs6Bridge.badP_eq]; exact h

theorem split17 (c : List Nat) (hc : c ∈ sexts 17) (hr : c.all (inR 17) = true) (hne : c ≠ []) (hb : bal 17 c = true) :
    has24 17 c = true := split24_of_pairs 16 (bad_of 17 Pairs6.p17) c hc hr hne hb
theorem split19 (c : List Nat) (hc : c ∈ sexts 19) (hr : c.all (inR 19) = true) (hne : c ≠ []) (hb : bal 19 c = true) :
    has24 19 c = true := split24_of_pairs 18 (bad_of 19 Pairs6.p19) c hc hr hne hb
theorem split23 (c : List Nat) (hc : c ∈ sexts 23) (hr : c.all (inR 23) = true) (hne : c ≠ []) (hb : bal 23 c = true) :
    has24 23 c = true := split24_of_pairs 22 (bad_of 23 Pairs6b.p23) c hc hr hne hb
theorem split29 (c : List Nat) (hc : c ∈ sexts 29) (hr : c.all (inR 29) = true) (hne : c ≠ []) (hb : bal 29 c = true) :
    has24 29 c = true := split24_of_pairs 28 (bad_of 29 Pairs6c.p29) c hc hr hne hb

end PairsSplitInst

#print axioms PairsSplitInst.bad_of
#print axioms PairsSplitInst.split17
#print axioms PairsSplitInst.split19
#print axioms PairsSplitInst.split23
#print axioms PairsSplitInst.split29

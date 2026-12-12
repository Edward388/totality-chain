/-
  hodge/Pairs6Iff2.lean — T41 cycle 908 (goal G529b, statements for p = 17, 19): from hodge/Pairs6 (Kamiak rfl),
  for every c in `sexts p`: bal p c = true → allPairs p 7 c = true (three complementary pairs), p = 17, 19.
  Built on Kamiak with hodge/Pairs6 (listed in KAMIAK_BUILD_ROOTS).

  Lean 4 core plus hodge/Pairs6 (badP, p17, p19), hodge/Pairs6Iff (mem_filter_of).
-/
import hodge.Pairs6
import hodge.Pairs6Iff

namespace Pairs6Iff2
open Indecomp Len6Decomp Pairs6

theorem of_bad_nil (p : Nat) (hb : badP p = []) (c : List Nat) (hc : c ∈ sexts p) (hbal : bal p c = true) :
    allPairs p 7 c = true := by
  cases ha : allPairs p 7 c with
  | true => rfl
  | false =>
    have hm := Pairs6Iff.mem_filter_of (fun c => bal p c && !allPairs p 7 c) c (sexts p) hc (by
      show (bal p c && !allPairs p 7 c) = true
      rw [hbal, ha]; rfl)
    have hm' : c ∈ badP p := hm
    rw [hb] at hm'; exact nomatch hm'

theorem pairs17 (c : List Nat) (hc : c ∈ sexts 17) (h : bal 17 c = true) : allPairs 17 7 c = true := of_bad_nil 17 p17 c hc h
theorem pairs19 (c : List Nat) (hc : c ∈ sexts 19) (h : bal 19 c = true) : allPairs 19 7 c = true := of_bad_nil 19 p19 c hc h

end Pairs6Iff2

#print axioms Pairs6Iff2.of_bad_nil
#print axioms Pairs6Iff2.pairs17
#print axioms Pairs6Iff2.pairs19

/-
  hodge/Pairs6Iff.lean — T41 cycle 890 (goal G586): the Pairs6Small computations as statements. For p = 5, 7, 11, 13
  and every c in `sexts p` (the sorted length-6 characters of the degree-p Fermat fourfold):
    bal p c = true  →  allPairs p 7 c = true
  i.e. every balanced fourfold character is three complementary pairs.

  Lean 4 core plus hodge/Pairs6Small (badP, q5 … q13).
-/
import hodge.Pairs6Small

namespace Pairs6Iff
open Indecomp Len6Decomp Pairs6Small

theorem mem_filter_of {α : Type} (f : α → Bool) (x : α) : ∀ l : List α, x ∈ l → f x = true → x ∈ l.filter f
  | [], h, _ => nomatch h
  | y :: l, h, hf => by
    cases hy : f y with
    | true =>
      have e : (y :: l).filter f = y :: l.filter f := by
        show (match f y with | true => y :: l.filter f | false => l.filter f) = _
        rw [hy]
      rw [e]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_filter_of f x l h' hf)
    | false =>
      have e : (y :: l).filter f = l.filter f := by
        show (match f y with | true => y :: l.filter f | false => l.filter f) = _
        rw [hy]
      rw [e]
      cases h with
      | head => rw [hy] at hf; exact nomatch hf
      | tail _ h' => exact mem_filter_of f x l h' hf

theorem of_bad_nil (p : Nat) (hb : badP p = []) (c : List Nat) (hc : c ∈ sexts p) (hbal : bal p c = true) :
    allPairs p 7 c = true := by
  cases ha : allPairs p 7 c with
  | true => rfl
  | false =>
    have hm := mem_filter_of (fun c => bal p c && !allPairs p 7 c) c (sexts p) hc (by
      show (bal p c && !allPairs p 7 c) = true
      rw [hbal, ha]; rfl)
    have hm' : c ∈ badP p := hm
    rw [hb] at hm'; exact nomatch hm'

theorem pairs5 (c : List Nat) (hc : c ∈ sexts 5) (h : bal 5 c = true) : allPairs 5 7 c = true := of_bad_nil 5 q5 c hc h
theorem pairs7 (c : List Nat) (hc : c ∈ sexts 7) (h : bal 7 c = true) : allPairs 7 7 c = true := of_bad_nil 7 q7 c hc h
theorem pairs11 (c : List Nat) (hc : c ∈ sexts 11) (h : bal 11 c = true) : allPairs 11 7 c = true := of_bad_nil 11 q11 c hc h
theorem pairs13 (c : List Nat) (hc : c ∈ sexts 13) (h : bal 13 c = true) : allPairs 13 7 c = true := of_bad_nil 13 q13 c hc h

end Pairs6Iff

#print axioms Pairs6Iff.mem_filter_of
#print axioms Pairs6Iff.of_bad_nil
#print axioms Pairs6Iff.pairs5
#print axioms Pairs6Iff.pairs7
#print axioms Pairs6Iff.pairs11
#print axioms Pairs6Iff.pairs13

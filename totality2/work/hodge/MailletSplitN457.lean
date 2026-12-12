/-
  hodge/MailletSplitN457.lean — T41 (goals G529b, G526b at p = 457): balanced characters of degree 457 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg457 and hodge/MailletSplit; the units 1 ≤ t ≤ 228 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg457
import hodge.MailletSplit

namespace MailletSplitN457
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 228).all (fun t => (FermatPrime.units 457).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 457) = true) (hb : Indecomp.bal 457 c = true) : Sym 457 c :=
  sym_of_all 228 c (MailletNeg457.pairs c (inR_all 457 c hr) (bal_half 457 228 units_ok c hb))

/-- Every balanced list with entries in (0, 457) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 457) = true) (hb : Indecomp.bal 457 c = true) :
    PairsSplit.allPairs 457 (c.length + 1) c = true :=
  pairs_of_sym 457 (fun x => odd_ne x 228) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 457) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 457) = true)
    (hb : Indecomp.bal 457 c = true) : Split24.has24 457 c = true :=
  split24_of_sym 456 (fun x => odd_ne x 228) c h6 hr (sym c hr hb)

end MailletSplitN457

#print axioms MailletSplitN457.units_ok
#print axioms MailletSplitN457.sym
#print axioms MailletSplitN457.all_pairs
#print axioms MailletSplitN457.split24

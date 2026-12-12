/-
  hodge/MailletSplitN547.lean — T41 (goals G529b, G526b at p = 547): balanced characters of degree 547 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg547 and hodge/MailletSplit; the units 1 ≤ t ≤ 273 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg547
import hodge.MailletSplit

namespace MailletSplitN547
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 273).all (fun t => (FermatPrime.units 547).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 547) = true) (hb : Indecomp.bal 547 c = true) : Sym 547 c :=
  sym_of_all 273 c (MailletNeg547.pairs c (inR_all 547 c hr) (bal_half 547 273 units_ok c hb))

/-- Every balanced list with entries in (0, 547) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 547) = true) (hb : Indecomp.bal 547 c = true) :
    PairsSplit.allPairs 547 (c.length + 1) c = true :=
  pairs_of_sym 547 (fun x => odd_ne x 273) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 547) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 547) = true)
    (hb : Indecomp.bal 547 c = true) : Split24.has24 547 c = true :=
  split24_of_sym 546 (fun x => odd_ne x 273) c h6 hr (sym c hr hb)

end MailletSplitN547

#print axioms MailletSplitN547.units_ok
#print axioms MailletSplitN547.sym
#print axioms MailletSplitN547.all_pairs
#print axioms MailletSplitN547.split24

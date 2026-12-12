/-
  hodge/MailletSplitN593.lean — T41 (goals G529b, G526b at p = 593): balanced characters of degree 593 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg593 and hodge/MailletSplit; the units 1 ≤ t ≤ 296 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg593
import hodge.MailletSplit

namespace MailletSplitN593
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 296).all (fun t => (FermatPrime.units 593).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 593) = true) (hb : Indecomp.bal 593 c = true) : Sym 593 c :=
  sym_of_all 296 c (MailletNeg593.pairs c (inR_all 593 c hr) (bal_half 593 296 units_ok c hb))

/-- Every balanced list with entries in (0, 593) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 593) = true) (hb : Indecomp.bal 593 c = true) :
    PairsSplit.allPairs 593 (c.length + 1) c = true :=
  pairs_of_sym 593 (fun x => odd_ne x 296) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 593) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 593) = true)
    (hb : Indecomp.bal 593 c = true) : Split24.has24 593 c = true :=
  split24_of_sym 592 (fun x => odd_ne x 296) c h6 hr (sym c hr hb)

end MailletSplitN593

#print axioms MailletSplitN593.units_ok
#print axioms MailletSplitN593.sym
#print axioms MailletSplitN593.all_pairs
#print axioms MailletSplitN593.split24

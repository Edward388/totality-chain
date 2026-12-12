/-
  hodge/MailletSplitN569.lean — T41 (goals G529b, G526b at p = 569): balanced characters of degree 569 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg569 and hodge/MailletSplit; the units 1 ≤ t ≤ 284 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg569
import hodge.MailletSplit

namespace MailletSplitN569
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 284).all (fun t => (FermatPrime.units 569).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 569) = true) (hb : Indecomp.bal 569 c = true) : Sym 569 c :=
  sym_of_all 284 c (MailletNeg569.pairs c (inR_all 569 c hr) (bal_half 569 284 units_ok c hb))

/-- Every balanced list with entries in (0, 569) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 569) = true) (hb : Indecomp.bal 569 c = true) :
    PairsSplit.allPairs 569 (c.length + 1) c = true :=
  pairs_of_sym 569 (fun x => odd_ne x 284) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 569) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 569) = true)
    (hb : Indecomp.bal 569 c = true) : Split24.has24 569 c = true :=
  split24_of_sym 568 (fun x => odd_ne x 284) c h6 hr (sym c hr hb)

end MailletSplitN569

#print axioms MailletSplitN569.units_ok
#print axioms MailletSplitN569.sym
#print axioms MailletSplitN569.all_pairs
#print axioms MailletSplitN569.split24

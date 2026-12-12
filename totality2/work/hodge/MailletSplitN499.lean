/-
  hodge/MailletSplitN499.lean — T41 (goals G529b, G526b at p = 499): balanced characters of degree 499 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg499 and hodge/MailletSplit; the units 1 ≤ t ≤ 249 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg499
import hodge.MailletSplit

namespace MailletSplitN499
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 249).all (fun t => (FermatPrime.units 499).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 499) = true) (hb : Indecomp.bal 499 c = true) : Sym 499 c :=
  sym_of_all 249 c (MailletNeg499.pairs c (inR_all 499 c hr) (bal_half 499 249 units_ok c hb))

/-- Every balanced list with entries in (0, 499) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 499) = true) (hb : Indecomp.bal 499 c = true) :
    PairsSplit.allPairs 499 (c.length + 1) c = true :=
  pairs_of_sym 499 (fun x => odd_ne x 249) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 499) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 499) = true)
    (hb : Indecomp.bal 499 c = true) : Split24.has24 499 c = true :=
  split24_of_sym 498 (fun x => odd_ne x 249) c h6 hr (sym c hr hb)

end MailletSplitN499

#print axioms MailletSplitN499.units_ok
#print axioms MailletSplitN499.sym
#print axioms MailletSplitN499.all_pairs
#print axioms MailletSplitN499.split24

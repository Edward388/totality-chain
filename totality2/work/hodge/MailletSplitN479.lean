/-
  hodge/MailletSplitN479.lean — T41 (goals G529b, G526b at p = 479): balanced characters of degree 479 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg479 and hodge/MailletSplit; the units 1 ≤ t ≤ 239 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg479
import hodge.MailletSplit

namespace MailletSplitN479
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 239).all (fun t => (FermatPrime.units 479).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 479) = true) (hb : Indecomp.bal 479 c = true) : Sym 479 c :=
  sym_of_all 239 c (MailletNeg479.pairs c (inR_all 479 c hr) (bal_half 479 239 units_ok c hb))

/-- Every balanced list with entries in (0, 479) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 479) = true) (hb : Indecomp.bal 479 c = true) :
    PairsSplit.allPairs 479 (c.length + 1) c = true :=
  pairs_of_sym 479 (fun x => odd_ne x 239) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 479) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 479) = true)
    (hb : Indecomp.bal 479 c = true) : Split24.has24 479 c = true :=
  split24_of_sym 478 (fun x => odd_ne x 239) c h6 hr (sym c hr hb)

end MailletSplitN479

#print axioms MailletSplitN479.units_ok
#print axioms MailletSplitN479.sym
#print axioms MailletSplitN479.all_pairs
#print axioms MailletSplitN479.split24

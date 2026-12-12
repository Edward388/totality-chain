/-
  hodge/MailletSplitN677.lean — T41 (goals G529b, G526b at p = 677): balanced characters of degree 677 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg677 and hodge/MailletSplit; the units 1 ≤ t ≤ 338 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg677
import hodge.MailletSplit

namespace MailletSplitN677
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 338).all (fun t => (FermatPrime.units 677).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 677) = true) (hb : Indecomp.bal 677 c = true) : Sym 677 c :=
  sym_of_all 338 c (MailletNeg677.pairs c (inR_all 677 c hr) (bal_half 677 338 units_ok c hb))

/-- Every balanced list with entries in (0, 677) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 677) = true) (hb : Indecomp.bal 677 c = true) :
    PairsSplit.allPairs 677 (c.length + 1) c = true :=
  pairs_of_sym 677 (fun x => odd_ne x 338) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 677) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 677) = true)
    (hb : Indecomp.bal 677 c = true) : Split24.has24 677 c = true :=
  split24_of_sym 676 (fun x => odd_ne x 338) c h6 hr (sym c hr hb)

end MailletSplitN677

#print axioms MailletSplitN677.units_ok
#print axioms MailletSplitN677.sym
#print axioms MailletSplitN677.all_pairs
#print axioms MailletSplitN677.split24

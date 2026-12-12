/-
  hodge/MailletSplitN661.lean — T41 (goals G529b, G526b at p = 661): balanced characters of degree 661 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg661 and hodge/MailletSplit; the units 1 ≤ t ≤ 330 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg661
import hodge.MailletSplit

namespace MailletSplitN661
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 330).all (fun t => (FermatPrime.units 661).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 661) = true) (hb : Indecomp.bal 661 c = true) : Sym 661 c :=
  sym_of_all 330 c (MailletNeg661.pairs c (inR_all 661 c hr) (bal_half 661 330 units_ok c hb))

/-- Every balanced list with entries in (0, 661) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 661) = true) (hb : Indecomp.bal 661 c = true) :
    PairsSplit.allPairs 661 (c.length + 1) c = true :=
  pairs_of_sym 661 (fun x => odd_ne x 330) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 661) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 661) = true)
    (hb : Indecomp.bal 661 c = true) : Split24.has24 661 c = true :=
  split24_of_sym 660 (fun x => odd_ne x 330) c h6 hr (sym c hr hb)

end MailletSplitN661

#print axioms MailletSplitN661.units_ok
#print axioms MailletSplitN661.sym
#print axioms MailletSplitN661.all_pairs
#print axioms MailletSplitN661.split24

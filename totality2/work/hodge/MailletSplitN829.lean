/-
  hodge/MailletSplitN829.lean — T41 (goals G529b, G526b at p = 829): balanced characters of degree 829 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg829 and hodge/MailletSplit; the units 1 ≤ t ≤ 414 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg829
import hodge.MailletSplit

namespace MailletSplitN829
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 414).all (fun t => (FermatPrime.units 829).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 829) = true) (hb : Indecomp.bal 829 c = true) : Sym 829 c :=
  sym_of_all 414 c (MailletNeg829.pairs c (inR_all 829 c hr) (bal_half 829 414 units_ok c hb))

/-- Every balanced list with entries in (0, 829) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 829) = true) (hb : Indecomp.bal 829 c = true) :
    PairsSplit.allPairs 829 (c.length + 1) c = true :=
  pairs_of_sym 829 (fun x => odd_ne x 414) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 829) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 829) = true)
    (hb : Indecomp.bal 829 c = true) : Split24.has24 829 c = true :=
  split24_of_sym 828 (fun x => odd_ne x 414) c h6 hr (sym c hr hb)

end MailletSplitN829

#print axioms MailletSplitN829.units_ok
#print axioms MailletSplitN829.sym
#print axioms MailletSplitN829.all_pairs
#print axioms MailletSplitN829.split24

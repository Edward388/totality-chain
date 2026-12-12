/-
  hodge/MailletSplitN859.lean — T41 (goals G529b, G526b at p = 859): balanced characters of degree 859 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg859 and hodge/MailletSplit; the units 1 ≤ t ≤ 429 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg859
import hodge.MailletSplit

namespace MailletSplitN859
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 429).all (fun t => (FermatPrime.units 859).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 859) = true) (hb : Indecomp.bal 859 c = true) : Sym 859 c :=
  sym_of_all 429 c (MailletNeg859.pairs c (inR_all 859 c hr) (bal_half 859 429 units_ok c hb))

/-- Every balanced list with entries in (0, 859) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 859) = true) (hb : Indecomp.bal 859 c = true) :
    PairsSplit.allPairs 859 (c.length + 1) c = true :=
  pairs_of_sym 859 (fun x => odd_ne x 429) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 859) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 859) = true)
    (hb : Indecomp.bal 859 c = true) : Split24.has24 859 c = true :=
  split24_of_sym 858 (fun x => odd_ne x 429) c h6 hr (sym c hr hb)

end MailletSplitN859

#print axioms MailletSplitN859.units_ok
#print axioms MailletSplitN859.sym
#print axioms MailletSplitN859.all_pairs
#print axioms MailletSplitN859.split24

/-
  hodge/MailletSplitN587.lean — T41 (goals G529b, G526b at p = 587): balanced characters of degree 587 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg587 and hodge/MailletSplit; the units 1 ≤ t ≤ 293 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg587
import hodge.MailletSplit

namespace MailletSplitN587
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 293).all (fun t => (FermatPrime.units 587).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 587) = true) (hb : Indecomp.bal 587 c = true) : Sym 587 c :=
  sym_of_all 293 c (MailletNeg587.pairs c (inR_all 587 c hr) (bal_half 587 293 units_ok c hb))

/-- Every balanced list with entries in (0, 587) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 587) = true) (hb : Indecomp.bal 587 c = true) :
    PairsSplit.allPairs 587 (c.length + 1) c = true :=
  pairs_of_sym 587 (fun x => odd_ne x 293) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 587) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 587) = true)
    (hb : Indecomp.bal 587 c = true) : Split24.has24 587 c = true :=
  split24_of_sym 586 (fun x => odd_ne x 293) c h6 hr (sym c hr hb)

end MailletSplitN587

#print axioms MailletSplitN587.units_ok
#print axioms MailletSplitN587.sym
#print axioms MailletSplitN587.all_pairs
#print axioms MailletSplitN587.split24

/-
  hodge/MailletSplitN757.lean — T41 (goals G529b, G526b at p = 757): balanced characters of degree 757 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg757 and hodge/MailletSplit; the units 1 ≤ t ≤ 378 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg757
import hodge.MailletSplit

namespace MailletSplitN757
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 378).all (fun t => (FermatPrime.units 757).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 757) = true) (hb : Indecomp.bal 757 c = true) : Sym 757 c :=
  sym_of_all 378 c (MailletNeg757.pairs c (inR_all 757 c hr) (bal_half 757 378 units_ok c hb))

/-- Every balanced list with entries in (0, 757) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 757) = true) (hb : Indecomp.bal 757 c = true) :
    PairsSplit.allPairs 757 (c.length + 1) c = true :=
  pairs_of_sym 757 (fun x => odd_ne x 378) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 757) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 757) = true)
    (hb : Indecomp.bal 757 c = true) : Split24.has24 757 c = true :=
  split24_of_sym 756 (fun x => odd_ne x 378) c h6 hr (sym c hr hb)

end MailletSplitN757

#print axioms MailletSplitN757.units_ok
#print axioms MailletSplitN757.sym
#print axioms MailletSplitN757.all_pairs
#print axioms MailletSplitN757.split24

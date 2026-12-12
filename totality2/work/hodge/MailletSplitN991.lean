/-
  hodge/MailletSplitN991.lean — T41 (goals G529b, G526b at p = 991): balanced characters of degree 991 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg991 and hodge/MailletSplit; the units 1 ≤ t ≤ 495 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg991
import hodge.MailletSplit

namespace MailletSplitN991
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 495).all (fun t => (FermatPrime.units 991).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 991) = true) (hb : Indecomp.bal 991 c = true) : Sym 991 c :=
  sym_of_all 495 c (MailletNeg991.pairs c (inR_all 991 c hr) (bal_half 991 495 units_ok c hb))

/-- Every balanced list with entries in (0, 991) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 991) = true) (hb : Indecomp.bal 991 c = true) :
    PairsSplit.allPairs 991 (c.length + 1) c = true :=
  pairs_of_sym 991 (fun x => odd_ne x 495) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 991) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 991) = true)
    (hb : Indecomp.bal 991 c = true) : Split24.has24 991 c = true :=
  split24_of_sym 990 (fun x => odd_ne x 495) c h6 hr (sym c hr hb)

end MailletSplitN991

#print axioms MailletSplitN991.units_ok
#print axioms MailletSplitN991.sym
#print axioms MailletSplitN991.all_pairs
#print axioms MailletSplitN991.split24

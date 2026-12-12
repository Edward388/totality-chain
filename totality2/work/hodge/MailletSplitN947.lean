/-
  hodge/MailletSplitN947.lean — T41 (goals G529b, G526b at p = 947): balanced characters of degree 947 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg947 and hodge/MailletSplit; the units 1 ≤ t ≤ 473 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg947
import hodge.MailletSplit

namespace MailletSplitN947
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 473).all (fun t => (FermatPrime.units 947).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 947) = true) (hb : Indecomp.bal 947 c = true) : Sym 947 c :=
  sym_of_all 473 c (MailletNeg947.pairs c (inR_all 947 c hr) (bal_half 947 473 units_ok c hb))

/-- Every balanced list with entries in (0, 947) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 947) = true) (hb : Indecomp.bal 947 c = true) :
    PairsSplit.allPairs 947 (c.length + 1) c = true :=
  pairs_of_sym 947 (fun x => odd_ne x 473) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 947) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 947) = true)
    (hb : Indecomp.bal 947 c = true) : Split24.has24 947 c = true :=
  split24_of_sym 946 (fun x => odd_ne x 473) c h6 hr (sym c hr hb)

end MailletSplitN947

#print axioms MailletSplitN947.units_ok
#print axioms MailletSplitN947.sym
#print axioms MailletSplitN947.all_pairs
#print axioms MailletSplitN947.split24

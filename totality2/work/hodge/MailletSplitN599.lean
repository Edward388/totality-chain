/-
  hodge/MailletSplitN599.lean — T41 (goals G529b, G526b at p = 599): balanced characters of degree 599 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg599 and hodge/MailletSplit; the units 1 ≤ t ≤ 299 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg599
import hodge.MailletSplit

namespace MailletSplitN599
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 299).all (fun t => (FermatPrime.units 599).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 599) = true) (hb : Indecomp.bal 599 c = true) : Sym 599 c :=
  sym_of_all 299 c (MailletNeg599.pairs c (inR_all 599 c hr) (bal_half 599 299 units_ok c hb))

/-- Every balanced list with entries in (0, 599) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 599) = true) (hb : Indecomp.bal 599 c = true) :
    PairsSplit.allPairs 599 (c.length + 1) c = true :=
  pairs_of_sym 599 (fun x => odd_ne x 299) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 599) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 599) = true)
    (hb : Indecomp.bal 599 c = true) : Split24.has24 599 c = true :=
  split24_of_sym 598 (fun x => odd_ne x 299) c h6 hr (sym c hr hb)

end MailletSplitN599

#print axioms MailletSplitN599.units_ok
#print axioms MailletSplitN599.sym
#print axioms MailletSplitN599.all_pairs
#print axioms MailletSplitN599.split24

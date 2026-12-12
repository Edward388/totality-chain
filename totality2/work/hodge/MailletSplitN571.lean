/-
  hodge/MailletSplitN571.lean — T41 (goals G529b, G526b at p = 571): balanced characters of degree 571 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg571 and hodge/MailletSplit; the units 1 ≤ t ≤ 285 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg571
import hodge.MailletSplit

namespace MailletSplitN571
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 285).all (fun t => (FermatPrime.units 571).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 571) = true) (hb : Indecomp.bal 571 c = true) : Sym 571 c :=
  sym_of_all 285 c (MailletNeg571.pairs c (inR_all 571 c hr) (bal_half 571 285 units_ok c hb))

/-- Every balanced list with entries in (0, 571) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 571) = true) (hb : Indecomp.bal 571 c = true) :
    PairsSplit.allPairs 571 (c.length + 1) c = true :=
  pairs_of_sym 571 (fun x => odd_ne x 285) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 571) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 571) = true)
    (hb : Indecomp.bal 571 c = true) : Split24.has24 571 c = true :=
  split24_of_sym 570 (fun x => odd_ne x 285) c h6 hr (sym c hr hb)

end MailletSplitN571

#print axioms MailletSplitN571.units_ok
#print axioms MailletSplitN571.sym
#print axioms MailletSplitN571.all_pairs
#print axioms MailletSplitN571.split24

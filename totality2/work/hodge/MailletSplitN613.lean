/-
  hodge/MailletSplitN613.lean — T41 (goals G529b, G526b at p = 613): balanced characters of degree 613 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg613 and hodge/MailletSplit; the units 1 ≤ t ≤ 306 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg613
import hodge.MailletSplit

namespace MailletSplitN613
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 306).all (fun t => (FermatPrime.units 613).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 613) = true) (hb : Indecomp.bal 613 c = true) : Sym 613 c :=
  sym_of_all 306 c (MailletNeg613.pairs c (inR_all 613 c hr) (bal_half 613 306 units_ok c hb))

/-- Every balanced list with entries in (0, 613) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 613) = true) (hb : Indecomp.bal 613 c = true) :
    PairsSplit.allPairs 613 (c.length + 1) c = true :=
  pairs_of_sym 613 (fun x => odd_ne x 306) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 613) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 613) = true)
    (hb : Indecomp.bal 613 c = true) : Split24.has24 613 c = true :=
  split24_of_sym 612 (fun x => odd_ne x 306) c h6 hr (sym c hr hb)

end MailletSplitN613

#print axioms MailletSplitN613.units_ok
#print axioms MailletSplitN613.sym
#print axioms MailletSplitN613.all_pairs
#print axioms MailletSplitN613.split24

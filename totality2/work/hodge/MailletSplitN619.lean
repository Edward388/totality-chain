/-
  hodge/MailletSplitN619.lean — T41 (goals G529b, G526b at p = 619): balanced characters of degree 619 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg619 and hodge/MailletSplit; the units 1 ≤ t ≤ 309 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg619
import hodge.MailletSplit

namespace MailletSplitN619
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 309).all (fun t => (FermatPrime.units 619).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 619) = true) (hb : Indecomp.bal 619 c = true) : Sym 619 c :=
  sym_of_all 309 c (MailletNeg619.pairs c (inR_all 619 c hr) (bal_half 619 309 units_ok c hb))

/-- Every balanced list with entries in (0, 619) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 619) = true) (hb : Indecomp.bal 619 c = true) :
    PairsSplit.allPairs 619 (c.length + 1) c = true :=
  pairs_of_sym 619 (fun x => odd_ne x 309) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 619) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 619) = true)
    (hb : Indecomp.bal 619 c = true) : Split24.has24 619 c = true :=
  split24_of_sym 618 (fun x => odd_ne x 309) c h6 hr (sym c hr hb)

end MailletSplitN619

#print axioms MailletSplitN619.units_ok
#print axioms MailletSplitN619.sym
#print axioms MailletSplitN619.all_pairs
#print axioms MailletSplitN619.split24

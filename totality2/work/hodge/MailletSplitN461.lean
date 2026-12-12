/-
  hodge/MailletSplitN461.lean — T41 (goals G529b, G526b at p = 461): balanced characters of degree 461 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg461 and hodge/MailletSplit; the units 1 ≤ t ≤ 230 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg461
import hodge.MailletSplit

namespace MailletSplitN461
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 230).all (fun t => (FermatPrime.units 461).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 461) = true) (hb : Indecomp.bal 461 c = true) : Sym 461 c :=
  sym_of_all 230 c (MailletNeg461.pairs c (inR_all 461 c hr) (bal_half 461 230 units_ok c hb))

/-- Every balanced list with entries in (0, 461) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 461) = true) (hb : Indecomp.bal 461 c = true) :
    PairsSplit.allPairs 461 (c.length + 1) c = true :=
  pairs_of_sym 461 (fun x => odd_ne x 230) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 461) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 461) = true)
    (hb : Indecomp.bal 461 c = true) : Split24.has24 461 c = true :=
  split24_of_sym 460 (fun x => odd_ne x 230) c h6 hr (sym c hr hb)

end MailletSplitN461

#print axioms MailletSplitN461.units_ok
#print axioms MailletSplitN461.sym
#print axioms MailletSplitN461.all_pairs
#print axioms MailletSplitN461.split24

/-
  hodge/MailletSplitN443.lean — T41 (goals G529b, G526b at p = 443): balanced characters of degree 443 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg443 and hodge/MailletSplit; the units 1 ≤ t ≤ 221 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg443
import hodge.MailletSplit

namespace MailletSplitN443
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 221).all (fun t => (FermatPrime.units 443).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 443) = true) (hb : Indecomp.bal 443 c = true) : Sym 443 c :=
  sym_of_all 221 c (MailletNeg443.pairs c (inR_all 443 c hr) (bal_half 443 221 units_ok c hb))

/-- Every balanced list with entries in (0, 443) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 443) = true) (hb : Indecomp.bal 443 c = true) :
    PairsSplit.allPairs 443 (c.length + 1) c = true :=
  pairs_of_sym 443 (fun x => odd_ne x 221) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 443) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 443) = true)
    (hb : Indecomp.bal 443 c = true) : Split24.has24 443 c = true :=
  split24_of_sym 442 (fun x => odd_ne x 221) c h6 hr (sym c hr hb)

end MailletSplitN443

#print axioms MailletSplitN443.units_ok
#print axioms MailletSplitN443.sym
#print axioms MailletSplitN443.all_pairs
#print axioms MailletSplitN443.split24

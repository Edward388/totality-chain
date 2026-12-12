/-
  hodge/MailletSplitN647.lean — T41 (goals G529b, G526b at p = 647): balanced characters of degree 647 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg647 and hodge/MailletSplit; the units 1 ≤ t ≤ 323 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg647
import hodge.MailletSplit

namespace MailletSplitN647
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 323).all (fun t => (FermatPrime.units 647).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 647) = true) (hb : Indecomp.bal 647 c = true) : Sym 647 c :=
  sym_of_all 323 c (MailletNeg647.pairs c (inR_all 647 c hr) (bal_half 647 323 units_ok c hb))

/-- Every balanced list with entries in (0, 647) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 647) = true) (hb : Indecomp.bal 647 c = true) :
    PairsSplit.allPairs 647 (c.length + 1) c = true :=
  pairs_of_sym 647 (fun x => odd_ne x 323) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 647) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 647) = true)
    (hb : Indecomp.bal 647 c = true) : Split24.has24 647 c = true :=
  split24_of_sym 646 (fun x => odd_ne x 323) c h6 hr (sym c hr hb)

end MailletSplitN647

#print axioms MailletSplitN647.units_ok
#print axioms MailletSplitN647.sym
#print axioms MailletSplitN647.all_pairs
#print axioms MailletSplitN647.split24

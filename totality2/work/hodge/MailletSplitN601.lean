/-
  hodge/MailletSplitN601.lean — T41 (goals G529b, G526b at p = 601): balanced characters of degree 601 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg601 and hodge/MailletSplit; the units 1 ≤ t ≤ 300 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg601
import hodge.MailletSplit

namespace MailletSplitN601
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 300).all (fun t => (FermatPrime.units 601).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 601) = true) (hb : Indecomp.bal 601 c = true) : Sym 601 c :=
  sym_of_all 300 c (MailletNeg601.pairs c (inR_all 601 c hr) (bal_half 601 300 units_ok c hb))

/-- Every balanced list with entries in (0, 601) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 601) = true) (hb : Indecomp.bal 601 c = true) :
    PairsSplit.allPairs 601 (c.length + 1) c = true :=
  pairs_of_sym 601 (fun x => odd_ne x 300) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 601) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 601) = true)
    (hb : Indecomp.bal 601 c = true) : Split24.has24 601 c = true :=
  split24_of_sym 600 (fun x => odd_ne x 300) c h6 hr (sym c hr hb)

end MailletSplitN601

#print axioms MailletSplitN601.units_ok
#print axioms MailletSplitN601.sym
#print axioms MailletSplitN601.all_pairs
#print axioms MailletSplitN601.split24

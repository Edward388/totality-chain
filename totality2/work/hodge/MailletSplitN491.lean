/-
  hodge/MailletSplitN491.lean — T41 (goals G529b, G526b at p = 491): balanced characters of degree 491 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg491 and hodge/MailletSplit; the units 1 ≤ t ≤ 245 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg491
import hodge.MailletSplit

namespace MailletSplitN491
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 245).all (fun t => (FermatPrime.units 491).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 491) = true) (hb : Indecomp.bal 491 c = true) : Sym 491 c :=
  sym_of_all 245 c (MailletNeg491.pairs c (inR_all 491 c hr) (bal_half 491 245 units_ok c hb))

/-- Every balanced list with entries in (0, 491) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 491) = true) (hb : Indecomp.bal 491 c = true) :
    PairsSplit.allPairs 491 (c.length + 1) c = true :=
  pairs_of_sym 491 (fun x => odd_ne x 245) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 491) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 491) = true)
    (hb : Indecomp.bal 491 c = true) : Split24.has24 491 c = true :=
  split24_of_sym 490 (fun x => odd_ne x 245) c h6 hr (sym c hr hb)

end MailletSplitN491

#print axioms MailletSplitN491.units_ok
#print axioms MailletSplitN491.sym
#print axioms MailletSplitN491.all_pairs
#print axioms MailletSplitN491.split24

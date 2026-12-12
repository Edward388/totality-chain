/-
  hodge/MailletSplitN733.lean — T41 (goals G529b, G526b at p = 733): balanced characters of degree 733 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg733 and hodge/MailletSplit; the units 1 ≤ t ≤ 366 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg733
import hodge.MailletSplit

namespace MailletSplitN733
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 366).all (fun t => (FermatPrime.units 733).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 733) = true) (hb : Indecomp.bal 733 c = true) : Sym 733 c :=
  sym_of_all 366 c (MailletNeg733.pairs c (inR_all 733 c hr) (bal_half 733 366 units_ok c hb))

/-- Every balanced list with entries in (0, 733) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 733) = true) (hb : Indecomp.bal 733 c = true) :
    PairsSplit.allPairs 733 (c.length + 1) c = true :=
  pairs_of_sym 733 (fun x => odd_ne x 366) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 733) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 733) = true)
    (hb : Indecomp.bal 733 c = true) : Split24.has24 733 c = true :=
  split24_of_sym 732 (fun x => odd_ne x 366) c h6 hr (sym c hr hb)

end MailletSplitN733

#print axioms MailletSplitN733.units_ok
#print axioms MailletSplitN733.sym
#print axioms MailletSplitN733.all_pairs
#print axioms MailletSplitN733.split24

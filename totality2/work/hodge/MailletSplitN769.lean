/-
  hodge/MailletSplitN769.lean — T41 (goals G529b, G526b at p = 769): balanced characters of degree 769 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg769 and hodge/MailletSplit; the units 1 ≤ t ≤ 384 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg769
import hodge.MailletSplit

namespace MailletSplitN769
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 384).all (fun t => (FermatPrime.units 769).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 769) = true) (hb : Indecomp.bal 769 c = true) : Sym 769 c :=
  sym_of_all 384 c (MailletNeg769.pairs c (inR_all 769 c hr) (bal_half 769 384 units_ok c hb))

/-- Every balanced list with entries in (0, 769) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 769) = true) (hb : Indecomp.bal 769 c = true) :
    PairsSplit.allPairs 769 (c.length + 1) c = true :=
  pairs_of_sym 769 (fun x => odd_ne x 384) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 769) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 769) = true)
    (hb : Indecomp.bal 769 c = true) : Split24.has24 769 c = true :=
  split24_of_sym 768 (fun x => odd_ne x 384) c h6 hr (sym c hr hb)

end MailletSplitN769

#print axioms MailletSplitN769.units_ok
#print axioms MailletSplitN769.sym
#print axioms MailletSplitN769.all_pairs
#print axioms MailletSplitN769.split24

/-
  hodge/MailletSplitN827.lean — T41 (goals G529b, G526b at p = 827): balanced characters of degree 827 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg827 and hodge/MailletSplit; the units 1 ≤ t ≤ 413 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg827
import hodge.MailletSplit

namespace MailletSplitN827
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 413).all (fun t => (FermatPrime.units 827).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 827) = true) (hb : Indecomp.bal 827 c = true) : Sym 827 c :=
  sym_of_all 413 c (MailletNeg827.pairs c (inR_all 827 c hr) (bal_half 827 413 units_ok c hb))

/-- Every balanced list with entries in (0, 827) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 827) = true) (hb : Indecomp.bal 827 c = true) :
    PairsSplit.allPairs 827 (c.length + 1) c = true :=
  pairs_of_sym 827 (fun x => odd_ne x 413) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 827) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 827) = true)
    (hb : Indecomp.bal 827 c = true) : Split24.has24 827 c = true :=
  split24_of_sym 826 (fun x => odd_ne x 413) c h6 hr (sym c hr hb)

end MailletSplitN827

#print axioms MailletSplitN827.units_ok
#print axioms MailletSplitN827.sym
#print axioms MailletSplitN827.all_pairs
#print axioms MailletSplitN827.split24

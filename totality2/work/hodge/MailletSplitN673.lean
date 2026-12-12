/-
  hodge/MailletSplitN673.lean — T41 (goals G529b, G526b at p = 673): balanced characters of degree 673 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg673 and hodge/MailletSplit; the units 1 ≤ t ≤ 336 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg673
import hodge.MailletSplit

namespace MailletSplitN673
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 336).all (fun t => (FermatPrime.units 673).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 673) = true) (hb : Indecomp.bal 673 c = true) : Sym 673 c :=
  sym_of_all 336 c (MailletNeg673.pairs c (inR_all 673 c hr) (bal_half 673 336 units_ok c hb))

/-- Every balanced list with entries in (0, 673) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 673) = true) (hb : Indecomp.bal 673 c = true) :
    PairsSplit.allPairs 673 (c.length + 1) c = true :=
  pairs_of_sym 673 (fun x => odd_ne x 336) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 673) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 673) = true)
    (hb : Indecomp.bal 673 c = true) : Split24.has24 673 c = true :=
  split24_of_sym 672 (fun x => odd_ne x 336) c h6 hr (sym c hr hb)

end MailletSplitN673

#print axioms MailletSplitN673.units_ok
#print axioms MailletSplitN673.sym
#print axioms MailletSplitN673.all_pairs
#print axioms MailletSplitN673.split24

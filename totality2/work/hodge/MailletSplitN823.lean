/-
  hodge/MailletSplitN823.lean — T41 (goals G529b, G526b at p = 823): balanced characters of degree 823 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg823 and hodge/MailletSplit; the units 1 ≤ t ≤ 411 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg823
import hodge.MailletSplit

namespace MailletSplitN823
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 411).all (fun t => (FermatPrime.units 823).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 823) = true) (hb : Indecomp.bal 823 c = true) : Sym 823 c :=
  sym_of_all 411 c (MailletNeg823.pairs c (inR_all 823 c hr) (bal_half 823 411 units_ok c hb))

/-- Every balanced list with entries in (0, 823) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 823) = true) (hb : Indecomp.bal 823 c = true) :
    PairsSplit.allPairs 823 (c.length + 1) c = true :=
  pairs_of_sym 823 (fun x => odd_ne x 411) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 823) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 823) = true)
    (hb : Indecomp.bal 823 c = true) : Split24.has24 823 c = true :=
  split24_of_sym 822 (fun x => odd_ne x 411) c h6 hr (sym c hr hb)

end MailletSplitN823

#print axioms MailletSplitN823.units_ok
#print axioms MailletSplitN823.sym
#print axioms MailletSplitN823.all_pairs
#print axioms MailletSplitN823.split24

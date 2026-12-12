/-
  hodge/MailletSplitN929.lean — T41 (goals G529b, G526b at p = 929): balanced characters of degree 929 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg929 and hodge/MailletSplit; the units 1 ≤ t ≤ 464 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg929
import hodge.MailletSplit

namespace MailletSplitN929
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 464).all (fun t => (FermatPrime.units 929).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 929) = true) (hb : Indecomp.bal 929 c = true) : Sym 929 c :=
  sym_of_all 464 c (MailletNeg929.pairs c (inR_all 929 c hr) (bal_half 929 464 units_ok c hb))

/-- Every balanced list with entries in (0, 929) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 929) = true) (hb : Indecomp.bal 929 c = true) :
    PairsSplit.allPairs 929 (c.length + 1) c = true :=
  pairs_of_sym 929 (fun x => odd_ne x 464) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 929) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 929) = true)
    (hb : Indecomp.bal 929 c = true) : Split24.has24 929 c = true :=
  split24_of_sym 928 (fun x => odd_ne x 464) c h6 hr (sym c hr hb)

end MailletSplitN929

#print axioms MailletSplitN929.units_ok
#print axioms MailletSplitN929.sym
#print axioms MailletSplitN929.all_pairs
#print axioms MailletSplitN929.split24

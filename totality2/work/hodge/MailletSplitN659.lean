/-
  hodge/MailletSplitN659.lean — T41 (goals G529b, G526b at p = 659): balanced characters of degree 659 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg659 and hodge/MailletSplit; the units 1 ≤ t ≤ 329 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg659
import hodge.MailletSplit

namespace MailletSplitN659
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 329).all (fun t => (FermatPrime.units 659).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 659) = true) (hb : Indecomp.bal 659 c = true) : Sym 659 c :=
  sym_of_all 329 c (MailletNeg659.pairs c (inR_all 659 c hr) (bal_half 659 329 units_ok c hb))

/-- Every balanced list with entries in (0, 659) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 659) = true) (hb : Indecomp.bal 659 c = true) :
    PairsSplit.allPairs 659 (c.length + 1) c = true :=
  pairs_of_sym 659 (fun x => odd_ne x 329) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 659) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 659) = true)
    (hb : Indecomp.bal 659 c = true) : Split24.has24 659 c = true :=
  split24_of_sym 658 (fun x => odd_ne x 329) c h6 hr (sym c hr hb)

end MailletSplitN659

#print axioms MailletSplitN659.units_ok
#print axioms MailletSplitN659.sym
#print axioms MailletSplitN659.all_pairs
#print axioms MailletSplitN659.split24

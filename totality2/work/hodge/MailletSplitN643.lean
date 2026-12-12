/-
  hodge/MailletSplitN643.lean — T41 (goals G529b, G526b at p = 643): balanced characters of degree 643 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg643 and hodge/MailletSplit; the units 1 ≤ t ≤ 321 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg643
import hodge.MailletSplit

namespace MailletSplitN643
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 321).all (fun t => (FermatPrime.units 643).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 643) = true) (hb : Indecomp.bal 643 c = true) : Sym 643 c :=
  sym_of_all 321 c (MailletNeg643.pairs c (inR_all 643 c hr) (bal_half 643 321 units_ok c hb))

/-- Every balanced list with entries in (0, 643) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 643) = true) (hb : Indecomp.bal 643 c = true) :
    PairsSplit.allPairs 643 (c.length + 1) c = true :=
  pairs_of_sym 643 (fun x => odd_ne x 321) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 643) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 643) = true)
    (hb : Indecomp.bal 643 c = true) : Split24.has24 643 c = true :=
  split24_of_sym 642 (fun x => odd_ne x 321) c h6 hr (sym c hr hb)

end MailletSplitN643

#print axioms MailletSplitN643.units_ok
#print axioms MailletSplitN643.sym
#print axioms MailletSplitN643.all_pairs
#print axioms MailletSplitN643.split24

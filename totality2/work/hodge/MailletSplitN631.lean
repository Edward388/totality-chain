/-
  hodge/MailletSplitN631.lean — T41 (goals G529b, G526b at p = 631): balanced characters of degree 631 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg631 and hodge/MailletSplit; the units 1 ≤ t ≤ 315 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg631
import hodge.MailletSplit

namespace MailletSplitN631
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 315).all (fun t => (FermatPrime.units 631).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 631) = true) (hb : Indecomp.bal 631 c = true) : Sym 631 c :=
  sym_of_all 315 c (MailletNeg631.pairs c (inR_all 631 c hr) (bal_half 631 315 units_ok c hb))

/-- Every balanced list with entries in (0, 631) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 631) = true) (hb : Indecomp.bal 631 c = true) :
    PairsSplit.allPairs 631 (c.length + 1) c = true :=
  pairs_of_sym 631 (fun x => odd_ne x 315) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 631) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 631) = true)
    (hb : Indecomp.bal 631 c = true) : Split24.has24 631 c = true :=
  split24_of_sym 630 (fun x => odd_ne x 315) c h6 hr (sym c hr hb)

end MailletSplitN631

#print axioms MailletSplitN631.units_ok
#print axioms MailletSplitN631.sym
#print axioms MailletSplitN631.all_pairs
#print axioms MailletSplitN631.split24

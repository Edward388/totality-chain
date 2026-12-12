/-
  hodge/MailletSplitN701.lean — T41 (goals G529b, G526b at p = 701): balanced characters of degree 701 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg701 and hodge/MailletSplit; the units 1 ≤ t ≤ 350 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg701
import hodge.MailletSplit

namespace MailletSplitN701
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 350).all (fun t => (FermatPrime.units 701).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 701) = true) (hb : Indecomp.bal 701 c = true) : Sym 701 c :=
  sym_of_all 350 c (MailletNeg701.pairs c (inR_all 701 c hr) (bal_half 701 350 units_ok c hb))

/-- Every balanced list with entries in (0, 701) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 701) = true) (hb : Indecomp.bal 701 c = true) :
    PairsSplit.allPairs 701 (c.length + 1) c = true :=
  pairs_of_sym 701 (fun x => odd_ne x 350) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 701) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 701) = true)
    (hb : Indecomp.bal 701 c = true) : Split24.has24 701 c = true :=
  split24_of_sym 700 (fun x => odd_ne x 350) c h6 hr (sym c hr hb)

end MailletSplitN701

#print axioms MailletSplitN701.units_ok
#print axioms MailletSplitN701.sym
#print axioms MailletSplitN701.all_pairs
#print axioms MailletSplitN701.split24

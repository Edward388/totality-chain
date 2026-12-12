/-
  hodge/MailletSplitN607.lean — T41 (goals G529b, G526b at p = 607): balanced characters of degree 607 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg607 and hodge/MailletSplit; the units 1 ≤ t ≤ 303 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg607
import hodge.MailletSplit

namespace MailletSplitN607
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 303).all (fun t => (FermatPrime.units 607).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 607) = true) (hb : Indecomp.bal 607 c = true) : Sym 607 c :=
  sym_of_all 303 c (MailletNeg607.pairs c (inR_all 607 c hr) (bal_half 607 303 units_ok c hb))

/-- Every balanced list with entries in (0, 607) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 607) = true) (hb : Indecomp.bal 607 c = true) :
    PairsSplit.allPairs 607 (c.length + 1) c = true :=
  pairs_of_sym 607 (fun x => odd_ne x 303) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 607) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 607) = true)
    (hb : Indecomp.bal 607 c = true) : Split24.has24 607 c = true :=
  split24_of_sym 606 (fun x => odd_ne x 303) c h6 hr (sym c hr hb)

end MailletSplitN607

#print axioms MailletSplitN607.units_ok
#print axioms MailletSplitN607.sym
#print axioms MailletSplitN607.all_pairs
#print axioms MailletSplitN607.split24

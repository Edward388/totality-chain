/-
  hodge/MailletSplitN727.lean — T41 (goals G529b, G526b at p = 727): balanced characters of degree 727 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg727 and hodge/MailletSplit; the units 1 ≤ t ≤ 363 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg727
import hodge.MailletSplit

namespace MailletSplitN727
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 363).all (fun t => (FermatPrime.units 727).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 727) = true) (hb : Indecomp.bal 727 c = true) : Sym 727 c :=
  sym_of_all 363 c (MailletNeg727.pairs c (inR_all 727 c hr) (bal_half 727 363 units_ok c hb))

/-- Every balanced list with entries in (0, 727) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 727) = true) (hb : Indecomp.bal 727 c = true) :
    PairsSplit.allPairs 727 (c.length + 1) c = true :=
  pairs_of_sym 727 (fun x => odd_ne x 363) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 727) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 727) = true)
    (hb : Indecomp.bal 727 c = true) : Split24.has24 727 c = true :=
  split24_of_sym 726 (fun x => odd_ne x 363) c h6 hr (sym c hr hb)

end MailletSplitN727

#print axioms MailletSplitN727.units_ok
#print axioms MailletSplitN727.sym
#print axioms MailletSplitN727.all_pairs
#print axioms MailletSplitN727.split24

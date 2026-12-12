/-
  hodge/MailletSplitN743.lean — T41 (goals G529b, G526b at p = 743): balanced characters of degree 743 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg743 and hodge/MailletSplit; the units 1 ≤ t ≤ 371 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg743
import hodge.MailletSplit

namespace MailletSplitN743
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 371).all (fun t => (FermatPrime.units 743).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 743) = true) (hb : Indecomp.bal 743 c = true) : Sym 743 c :=
  sym_of_all 371 c (MailletNeg743.pairs c (inR_all 743 c hr) (bal_half 743 371 units_ok c hb))

/-- Every balanced list with entries in (0, 743) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 743) = true) (hb : Indecomp.bal 743 c = true) :
    PairsSplit.allPairs 743 (c.length + 1) c = true :=
  pairs_of_sym 743 (fun x => odd_ne x 371) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 743) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 743) = true)
    (hb : Indecomp.bal 743 c = true) : Split24.has24 743 c = true :=
  split24_of_sym 742 (fun x => odd_ne x 371) c h6 hr (sym c hr hb)

end MailletSplitN743

#print axioms MailletSplitN743.units_ok
#print axioms MailletSplitN743.sym
#print axioms MailletSplitN743.all_pairs
#print axioms MailletSplitN743.split24

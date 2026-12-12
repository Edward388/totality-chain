/-
  hodge/MailletSplitN937.lean — T41 (goals G529b, G526b at p = 937): balanced characters of degree 937 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg937 and hodge/MailletSplit; the units 1 ≤ t ≤ 468 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg937
import hodge.MailletSplit

namespace MailletSplitN937
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 468).all (fun t => (FermatPrime.units 937).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 937) = true) (hb : Indecomp.bal 937 c = true) : Sym 937 c :=
  sym_of_all 468 c (MailletNeg937.pairs c (inR_all 937 c hr) (bal_half 937 468 units_ok c hb))

/-- Every balanced list with entries in (0, 937) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 937) = true) (hb : Indecomp.bal 937 c = true) :
    PairsSplit.allPairs 937 (c.length + 1) c = true :=
  pairs_of_sym 937 (fun x => odd_ne x 468) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 937) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 937) = true)
    (hb : Indecomp.bal 937 c = true) : Split24.has24 937 c = true :=
  split24_of_sym 936 (fun x => odd_ne x 468) c h6 hr (sym c hr hb)

end MailletSplitN937

#print axioms MailletSplitN937.units_ok
#print axioms MailletSplitN937.sym
#print axioms MailletSplitN937.all_pairs
#print axioms MailletSplitN937.split24

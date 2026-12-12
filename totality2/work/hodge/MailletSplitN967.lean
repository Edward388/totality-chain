/-
  hodge/MailletSplitN967.lean — T41 (goals G529b, G526b at p = 967): balanced characters of degree 967 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg967 and hodge/MailletSplit; the units 1 ≤ t ≤ 483 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg967
import hodge.MailletSplit

namespace MailletSplitN967
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 483).all (fun t => (FermatPrime.units 967).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 967) = true) (hb : Indecomp.bal 967 c = true) : Sym 967 c :=
  sym_of_all 483 c (MailletNeg967.pairs c (inR_all 967 c hr) (bal_half 967 483 units_ok c hb))

/-- Every balanced list with entries in (0, 967) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 967) = true) (hb : Indecomp.bal 967 c = true) :
    PairsSplit.allPairs 967 (c.length + 1) c = true :=
  pairs_of_sym 967 (fun x => odd_ne x 483) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 967) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 967) = true)
    (hb : Indecomp.bal 967 c = true) : Split24.has24 967 c = true :=
  split24_of_sym 966 (fun x => odd_ne x 483) c h6 hr (sym c hr hb)

end MailletSplitN967

#print axioms MailletSplitN967.units_ok
#print axioms MailletSplitN967.sym
#print axioms MailletSplitN967.all_pairs
#print axioms MailletSplitN967.split24

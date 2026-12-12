/-
  hodge/MailletSplitN877.lean — T41 (goals G529b, G526b at p = 877): balanced characters of degree 877 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg877 and hodge/MailletSplit; the units 1 ≤ t ≤ 438 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg877
import hodge.MailletSplit

namespace MailletSplitN877
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 438).all (fun t => (FermatPrime.units 877).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 877) = true) (hb : Indecomp.bal 877 c = true) : Sym 877 c :=
  sym_of_all 438 c (MailletNeg877.pairs c (inR_all 877 c hr) (bal_half 877 438 units_ok c hb))

/-- Every balanced list with entries in (0, 877) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 877) = true) (hb : Indecomp.bal 877 c = true) :
    PairsSplit.allPairs 877 (c.length + 1) c = true :=
  pairs_of_sym 877 (fun x => odd_ne x 438) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 877) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 877) = true)
    (hb : Indecomp.bal 877 c = true) : Split24.has24 877 c = true :=
  split24_of_sym 876 (fun x => odd_ne x 438) c h6 hr (sym c hr hb)

end MailletSplitN877

#print axioms MailletSplitN877.units_ok
#print axioms MailletSplitN877.sym
#print axioms MailletSplitN877.all_pairs
#print axioms MailletSplitN877.split24

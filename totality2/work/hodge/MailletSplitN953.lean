/-
  hodge/MailletSplitN953.lean — T41 (goals G529b, G526b at p = 953): balanced characters of degree 953 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg953 and hodge/MailletSplit; the units 1 ≤ t ≤ 476 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg953
import hodge.MailletSplit

namespace MailletSplitN953
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 476).all (fun t => (FermatPrime.units 953).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 953) = true) (hb : Indecomp.bal 953 c = true) : Sym 953 c :=
  sym_of_all 476 c (MailletNeg953.pairs c (inR_all 953 c hr) (bal_half 953 476 units_ok c hb))

/-- Every balanced list with entries in (0, 953) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 953) = true) (hb : Indecomp.bal 953 c = true) :
    PairsSplit.allPairs 953 (c.length + 1) c = true :=
  pairs_of_sym 953 (fun x => odd_ne x 476) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 953) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 953) = true)
    (hb : Indecomp.bal 953 c = true) : Split24.has24 953 c = true :=
  split24_of_sym 952 (fun x => odd_ne x 476) c h6 hr (sym c hr hb)

end MailletSplitN953

#print axioms MailletSplitN953.units_ok
#print axioms MailletSplitN953.sym
#print axioms MailletSplitN953.all_pairs
#print axioms MailletSplitN953.split24

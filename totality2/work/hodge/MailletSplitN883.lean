/-
  hodge/MailletSplitN883.lean — T41 (goals G529b, G526b at p = 883): balanced characters of degree 883 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg883 and hodge/MailletSplit; the units 1 ≤ t ≤ 441 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg883
import hodge.MailletSplit

namespace MailletSplitN883
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 441).all (fun t => (FermatPrime.units 883).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 883) = true) (hb : Indecomp.bal 883 c = true) : Sym 883 c :=
  sym_of_all 441 c (MailletNeg883.pairs c (inR_all 883 c hr) (bal_half 883 441 units_ok c hb))

/-- Every balanced list with entries in (0, 883) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 883) = true) (hb : Indecomp.bal 883 c = true) :
    PairsSplit.allPairs 883 (c.length + 1) c = true :=
  pairs_of_sym 883 (fun x => odd_ne x 441) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 883) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 883) = true)
    (hb : Indecomp.bal 883 c = true) : Split24.has24 883 c = true :=
  split24_of_sym 882 (fun x => odd_ne x 441) c h6 hr (sym c hr hb)

end MailletSplitN883

#print axioms MailletSplitN883.units_ok
#print axioms MailletSplitN883.sym
#print axioms MailletSplitN883.all_pairs
#print axioms MailletSplitN883.split24

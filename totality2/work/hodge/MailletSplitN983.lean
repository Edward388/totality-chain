/-
  hodge/MailletSplitN983.lean — T41 (goals G529b, G526b at p = 983): balanced characters of degree 983 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg983 and hodge/MailletSplit; the units 1 ≤ t ≤ 491 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg983
import hodge.MailletSplit

namespace MailletSplitN983
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 491).all (fun t => (FermatPrime.units 983).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 983) = true) (hb : Indecomp.bal 983 c = true) : Sym 983 c :=
  sym_of_all 491 c (MailletNeg983.pairs c (inR_all 983 c hr) (bal_half 983 491 units_ok c hb))

/-- Every balanced list with entries in (0, 983) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 983) = true) (hb : Indecomp.bal 983 c = true) :
    PairsSplit.allPairs 983 (c.length + 1) c = true :=
  pairs_of_sym 983 (fun x => odd_ne x 491) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 983) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 983) = true)
    (hb : Indecomp.bal 983 c = true) : Split24.has24 983 c = true :=
  split24_of_sym 982 (fun x => odd_ne x 491) c h6 hr (sym c hr hb)

end MailletSplitN983

#print axioms MailletSplitN983.units_ok
#print axioms MailletSplitN983.sym
#print axioms MailletSplitN983.all_pairs
#print axioms MailletSplitN983.split24

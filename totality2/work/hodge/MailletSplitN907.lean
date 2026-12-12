/-
  hodge/MailletSplitN907.lean — T41 (goals G529b, G526b at p = 907): balanced characters of degree 907 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg907 and hodge/MailletSplit; the units 1 ≤ t ≤ 453 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg907
import hodge.MailletSplit

namespace MailletSplitN907
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 453).all (fun t => (FermatPrime.units 907).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 907) = true) (hb : Indecomp.bal 907 c = true) : Sym 907 c :=
  sym_of_all 453 c (MailletNeg907.pairs c (inR_all 907 c hr) (bal_half 907 453 units_ok c hb))

/-- Every balanced list with entries in (0, 907) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 907) = true) (hb : Indecomp.bal 907 c = true) :
    PairsSplit.allPairs 907 (c.length + 1) c = true :=
  pairs_of_sym 907 (fun x => odd_ne x 453) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 907) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 907) = true)
    (hb : Indecomp.bal 907 c = true) : Split24.has24 907 c = true :=
  split24_of_sym 906 (fun x => odd_ne x 453) c h6 hr (sym c hr hb)

end MailletSplitN907

#print axioms MailletSplitN907.units_ok
#print axioms MailletSplitN907.sym
#print axioms MailletSplitN907.all_pairs
#print axioms MailletSplitN907.split24

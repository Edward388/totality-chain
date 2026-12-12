/-
  hodge/MailletSplitN521.lean — T41 (goals G529b, G526b at p = 521): balanced characters of degree 521 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg521 and hodge/MailletSplit; the units 1 ≤ t ≤ 260 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg521
import hodge.MailletSplit

namespace MailletSplitN521
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 260).all (fun t => (FermatPrime.units 521).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 521) = true) (hb : Indecomp.bal 521 c = true) : Sym 521 c :=
  sym_of_all 260 c (MailletNeg521.pairs c (inR_all 521 c hr) (bal_half 521 260 units_ok c hb))

/-- Every balanced list with entries in (0, 521) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 521) = true) (hb : Indecomp.bal 521 c = true) :
    PairsSplit.allPairs 521 (c.length + 1) c = true :=
  pairs_of_sym 521 (fun x => odd_ne x 260) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 521) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 521) = true)
    (hb : Indecomp.bal 521 c = true) : Split24.has24 521 c = true :=
  split24_of_sym 520 (fun x => odd_ne x 260) c h6 hr (sym c hr hb)

end MailletSplitN521

#print axioms MailletSplitN521.units_ok
#print axioms MailletSplitN521.sym
#print axioms MailletSplitN521.all_pairs
#print axioms MailletSplitN521.split24

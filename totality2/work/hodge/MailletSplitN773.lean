/-
  hodge/MailletSplitN773.lean — T41 (goals G529b, G526b at p = 773): balanced characters of degree 773 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg773 and hodge/MailletSplit; the units 1 ≤ t ≤ 386 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg773
import hodge.MailletSplit

namespace MailletSplitN773
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 386).all (fun t => (FermatPrime.units 773).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 773) = true) (hb : Indecomp.bal 773 c = true) : Sym 773 c :=
  sym_of_all 386 c (MailletNeg773.pairs c (inR_all 773 c hr) (bal_half 773 386 units_ok c hb))

/-- Every balanced list with entries in (0, 773) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 773) = true) (hb : Indecomp.bal 773 c = true) :
    PairsSplit.allPairs 773 (c.length + 1) c = true :=
  pairs_of_sym 773 (fun x => odd_ne x 386) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 773) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 773) = true)
    (hb : Indecomp.bal 773 c = true) : Split24.has24 773 c = true :=
  split24_of_sym 772 (fun x => odd_ne x 386) c h6 hr (sym c hr hb)

end MailletSplitN773

#print axioms MailletSplitN773.units_ok
#print axioms MailletSplitN773.sym
#print axioms MailletSplitN773.all_pairs
#print axioms MailletSplitN773.split24

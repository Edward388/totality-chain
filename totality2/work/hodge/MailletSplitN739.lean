/-
  hodge/MailletSplitN739.lean — T41 (goals G529b, G526b at p = 739): balanced characters of degree 739 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg739 and hodge/MailletSplit; the units 1 ≤ t ≤ 369 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg739
import hodge.MailletSplit

namespace MailletSplitN739
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 369).all (fun t => (FermatPrime.units 739).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 739) = true) (hb : Indecomp.bal 739 c = true) : Sym 739 c :=
  sym_of_all 369 c (MailletNeg739.pairs c (inR_all 739 c hr) (bal_half 739 369 units_ok c hb))

/-- Every balanced list with entries in (0, 739) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 739) = true) (hb : Indecomp.bal 739 c = true) :
    PairsSplit.allPairs 739 (c.length + 1) c = true :=
  pairs_of_sym 739 (fun x => odd_ne x 369) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 739) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 739) = true)
    (hb : Indecomp.bal 739 c = true) : Split24.has24 739 c = true :=
  split24_of_sym 738 (fun x => odd_ne x 369) c h6 hr (sym c hr hb)

end MailletSplitN739

#print axioms MailletSplitN739.units_ok
#print axioms MailletSplitN739.sym
#print axioms MailletSplitN739.all_pairs
#print axioms MailletSplitN739.split24

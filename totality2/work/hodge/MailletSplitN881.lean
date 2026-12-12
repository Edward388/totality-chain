/-
  hodge/MailletSplitN881.lean — T41 (goals G529b, G526b at p = 881): balanced characters of degree 881 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg881 and hodge/MailletSplit; the units 1 ≤ t ≤ 440 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg881
import hodge.MailletSplit

namespace MailletSplitN881
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 440).all (fun t => (FermatPrime.units 881).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 881) = true) (hb : Indecomp.bal 881 c = true) : Sym 881 c :=
  sym_of_all 440 c (MailletNeg881.pairs c (inR_all 881 c hr) (bal_half 881 440 units_ok c hb))

/-- Every balanced list with entries in (0, 881) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 881) = true) (hb : Indecomp.bal 881 c = true) :
    PairsSplit.allPairs 881 (c.length + 1) c = true :=
  pairs_of_sym 881 (fun x => odd_ne x 440) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 881) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 881) = true)
    (hb : Indecomp.bal 881 c = true) : Split24.has24 881 c = true :=
  split24_of_sym 880 (fun x => odd_ne x 440) c h6 hr (sym c hr hb)

end MailletSplitN881

#print axioms MailletSplitN881.units_ok
#print axioms MailletSplitN881.sym
#print axioms MailletSplitN881.all_pairs
#print axioms MailletSplitN881.split24

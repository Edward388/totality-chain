/-
  hodge/MailletSplitN853.lean — T41 (goals G529b, G526b at p = 853): balanced characters of degree 853 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg853 and hodge/MailletSplit; the units 1 ≤ t ≤ 426 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg853
import hodge.MailletSplit

namespace MailletSplitN853
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 426).all (fun t => (FermatPrime.units 853).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 853) = true) (hb : Indecomp.bal 853 c = true) : Sym 853 c :=
  sym_of_all 426 c (MailletNeg853.pairs c (inR_all 853 c hr) (bal_half 853 426 units_ok c hb))

/-- Every balanced list with entries in (0, 853) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 853) = true) (hb : Indecomp.bal 853 c = true) :
    PairsSplit.allPairs 853 (c.length + 1) c = true :=
  pairs_of_sym 853 (fun x => odd_ne x 426) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 853) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 853) = true)
    (hb : Indecomp.bal 853 c = true) : Split24.has24 853 c = true :=
  split24_of_sym 852 (fun x => odd_ne x 426) c h6 hr (sym c hr hb)

end MailletSplitN853

#print axioms MailletSplitN853.units_ok
#print axioms MailletSplitN853.sym
#print axioms MailletSplitN853.all_pairs
#print axioms MailletSplitN853.split24

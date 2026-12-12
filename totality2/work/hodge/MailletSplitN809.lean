/-
  hodge/MailletSplitN809.lean — T41 (goals G529b, G526b at p = 809): balanced characters of degree 809 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg809 and hodge/MailletSplit; the units 1 ≤ t ≤ 404 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg809
import hodge.MailletSplit

namespace MailletSplitN809
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 404).all (fun t => (FermatPrime.units 809).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 809) = true) (hb : Indecomp.bal 809 c = true) : Sym 809 c :=
  sym_of_all 404 c (MailletNeg809.pairs c (inR_all 809 c hr) (bal_half 809 404 units_ok c hb))

/-- Every balanced list with entries in (0, 809) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 809) = true) (hb : Indecomp.bal 809 c = true) :
    PairsSplit.allPairs 809 (c.length + 1) c = true :=
  pairs_of_sym 809 (fun x => odd_ne x 404) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 809) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 809) = true)
    (hb : Indecomp.bal 809 c = true) : Split24.has24 809 c = true :=
  split24_of_sym 808 (fun x => odd_ne x 404) c h6 hr (sym c hr hb)

end MailletSplitN809

#print axioms MailletSplitN809.units_ok
#print axioms MailletSplitN809.sym
#print axioms MailletSplitN809.all_pairs
#print axioms MailletSplitN809.split24

/-
  hodge/MailletSplitN617.lean — T41 (goals G529b, G526b at p = 617): balanced characters of degree 617 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg617 and hodge/MailletSplit; the units 1 ≤ t ≤ 308 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg617
import hodge.MailletSplit

namespace MailletSplitN617
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 308).all (fun t => (FermatPrime.units 617).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 617) = true) (hb : Indecomp.bal 617 c = true) : Sym 617 c :=
  sym_of_all 308 c (MailletNeg617.pairs c (inR_all 617 c hr) (bal_half 617 308 units_ok c hb))

/-- Every balanced list with entries in (0, 617) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 617) = true) (hb : Indecomp.bal 617 c = true) :
    PairsSplit.allPairs 617 (c.length + 1) c = true :=
  pairs_of_sym 617 (fun x => odd_ne x 308) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 617) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 617) = true)
    (hb : Indecomp.bal 617 c = true) : Split24.has24 617 c = true :=
  split24_of_sym 616 (fun x => odd_ne x 308) c h6 hr (sym c hr hb)

end MailletSplitN617

#print axioms MailletSplitN617.units_ok
#print axioms MailletSplitN617.sym
#print axioms MailletSplitN617.all_pairs
#print axioms MailletSplitN617.split24

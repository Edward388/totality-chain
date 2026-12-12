/-
  hodge/MailletSplitN787.lean — T41 (goals G529b, G526b at p = 787): balanced characters of degree 787 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg787 and hodge/MailletSplit; the units 1 ≤ t ≤ 393 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg787
import hodge.MailletSplit

namespace MailletSplitN787
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 393).all (fun t => (FermatPrime.units 787).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 787) = true) (hb : Indecomp.bal 787 c = true) : Sym 787 c :=
  sym_of_all 393 c (MailletNeg787.pairs c (inR_all 787 c hr) (bal_half 787 393 units_ok c hb))

/-- Every balanced list with entries in (0, 787) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 787) = true) (hb : Indecomp.bal 787 c = true) :
    PairsSplit.allPairs 787 (c.length + 1) c = true :=
  pairs_of_sym 787 (fun x => odd_ne x 393) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 787) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 787) = true)
    (hb : Indecomp.bal 787 c = true) : Split24.has24 787 c = true :=
  split24_of_sym 786 (fun x => odd_ne x 393) c h6 hr (sym c hr hb)

end MailletSplitN787

#print axioms MailletSplitN787.units_ok
#print axioms MailletSplitN787.sym
#print axioms MailletSplitN787.all_pairs
#print axioms MailletSplitN787.split24

/-
  hodge/MailletSplitN509.lean — T41 (goals G529b, G526b at p = 509): balanced characters of degree 509 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg509 and hodge/MailletSplit; the units 1 ≤ t ≤ 254 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg509
import hodge.MailletSplit

namespace MailletSplitN509
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 254).all (fun t => (FermatPrime.units 509).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 509) = true) (hb : Indecomp.bal 509 c = true) : Sym 509 c :=
  sym_of_all 254 c (MailletNeg509.pairs c (inR_all 509 c hr) (bal_half 509 254 units_ok c hb))

/-- Every balanced list with entries in (0, 509) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 509) = true) (hb : Indecomp.bal 509 c = true) :
    PairsSplit.allPairs 509 (c.length + 1) c = true :=
  pairs_of_sym 509 (fun x => odd_ne x 254) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 509) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 509) = true)
    (hb : Indecomp.bal 509 c = true) : Split24.has24 509 c = true :=
  split24_of_sym 508 (fun x => odd_ne x 254) c h6 hr (sym c hr hb)

end MailletSplitN509

#print axioms MailletSplitN509.units_ok
#print axioms MailletSplitN509.sym
#print axioms MailletSplitN509.all_pairs
#print axioms MailletSplitN509.split24

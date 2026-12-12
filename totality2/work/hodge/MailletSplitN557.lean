/-
  hodge/MailletSplitN557.lean — T41 (goals G529b, G526b at p = 557): balanced characters of degree 557 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg557 and hodge/MailletSplit; the units 1 ≤ t ≤ 278 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg557
import hodge.MailletSplit

namespace MailletSplitN557
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 278).all (fun t => (FermatPrime.units 557).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 557) = true) (hb : Indecomp.bal 557 c = true) : Sym 557 c :=
  sym_of_all 278 c (MailletNeg557.pairs c (inR_all 557 c hr) (bal_half 557 278 units_ok c hb))

/-- Every balanced list with entries in (0, 557) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 557) = true) (hb : Indecomp.bal 557 c = true) :
    PairsSplit.allPairs 557 (c.length + 1) c = true :=
  pairs_of_sym 557 (fun x => odd_ne x 278) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 557) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 557) = true)
    (hb : Indecomp.bal 557 c = true) : Split24.has24 557 c = true :=
  split24_of_sym 556 (fun x => odd_ne x 278) c h6 hr (sym c hr hb)

end MailletSplitN557

#print axioms MailletSplitN557.units_ok
#print axioms MailletSplitN557.sym
#print axioms MailletSplitN557.all_pairs
#print axioms MailletSplitN557.split24

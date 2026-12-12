/-
  hodge/MailletSplitN751.lean — T41 (goals G529b, G526b at p = 751): balanced characters of degree 751 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg751 and hodge/MailletSplit; the units 1 ≤ t ≤ 375 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg751
import hodge.MailletSplit

namespace MailletSplitN751
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 375).all (fun t => (FermatPrime.units 751).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 751) = true) (hb : Indecomp.bal 751 c = true) : Sym 751 c :=
  sym_of_all 375 c (MailletNeg751.pairs c (inR_all 751 c hr) (bal_half 751 375 units_ok c hb))

/-- Every balanced list with entries in (0, 751) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 751) = true) (hb : Indecomp.bal 751 c = true) :
    PairsSplit.allPairs 751 (c.length + 1) c = true :=
  pairs_of_sym 751 (fun x => odd_ne x 375) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 751) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 751) = true)
    (hb : Indecomp.bal 751 c = true) : Split24.has24 751 c = true :=
  split24_of_sym 750 (fun x => odd_ne x 375) c h6 hr (sym c hr hb)

end MailletSplitN751

#print axioms MailletSplitN751.units_ok
#print axioms MailletSplitN751.sym
#print axioms MailletSplitN751.all_pairs
#print axioms MailletSplitN751.split24

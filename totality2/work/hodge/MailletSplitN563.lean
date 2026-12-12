/-
  hodge/MailletSplitN563.lean — T41 (goals G529b, G526b at p = 563): balanced characters of degree 563 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg563 and hodge/MailletSplit; the units 1 ≤ t ≤ 281 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg563
import hodge.MailletSplit

namespace MailletSplitN563
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 281).all (fun t => (FermatPrime.units 563).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 563) = true) (hb : Indecomp.bal 563 c = true) : Sym 563 c :=
  sym_of_all 281 c (MailletNeg563.pairs c (inR_all 563 c hr) (bal_half 563 281 units_ok c hb))

/-- Every balanced list with entries in (0, 563) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 563) = true) (hb : Indecomp.bal 563 c = true) :
    PairsSplit.allPairs 563 (c.length + 1) c = true :=
  pairs_of_sym 563 (fun x => odd_ne x 281) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 563) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 563) = true)
    (hb : Indecomp.bal 563 c = true) : Split24.has24 563 c = true :=
  split24_of_sym 562 (fun x => odd_ne x 281) c h6 hr (sym c hr hb)

end MailletSplitN563

#print axioms MailletSplitN563.units_ok
#print axioms MailletSplitN563.sym
#print axioms MailletSplitN563.all_pairs
#print axioms MailletSplitN563.split24

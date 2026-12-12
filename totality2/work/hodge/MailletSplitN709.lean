/-
  hodge/MailletSplitN709.lean — T41 (goals G529b, G526b at p = 709): balanced characters of degree 709 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg709 and hodge/MailletSplit; the units 1 ≤ t ≤ 354 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg709
import hodge.MailletSplit

namespace MailletSplitN709
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 354).all (fun t => (FermatPrime.units 709).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 709) = true) (hb : Indecomp.bal 709 c = true) : Sym 709 c :=
  sym_of_all 354 c (MailletNeg709.pairs c (inR_all 709 c hr) (bal_half 709 354 units_ok c hb))

/-- Every balanced list with entries in (0, 709) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 709) = true) (hb : Indecomp.bal 709 c = true) :
    PairsSplit.allPairs 709 (c.length + 1) c = true :=
  pairs_of_sym 709 (fun x => odd_ne x 354) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 709) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 709) = true)
    (hb : Indecomp.bal 709 c = true) : Split24.has24 709 c = true :=
  split24_of_sym 708 (fun x => odd_ne x 354) c h6 hr (sym c hr hb)

end MailletSplitN709

#print axioms MailletSplitN709.units_ok
#print axioms MailletSplitN709.sym
#print axioms MailletSplitN709.all_pairs
#print axioms MailletSplitN709.split24

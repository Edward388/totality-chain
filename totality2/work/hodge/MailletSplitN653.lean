/-
  hodge/MailletSplitN653.lean — T41 (goals G529b, G526b at p = 653): balanced characters of degree 653 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg653 and hodge/MailletSplit; the units 1 ≤ t ≤ 326 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg653
import hodge.MailletSplit

namespace MailletSplitN653
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 326).all (fun t => (FermatPrime.units 653).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 653) = true) (hb : Indecomp.bal 653 c = true) : Sym 653 c :=
  sym_of_all 326 c (MailletNeg653.pairs c (inR_all 653 c hr) (bal_half 653 326 units_ok c hb))

/-- Every balanced list with entries in (0, 653) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 653) = true) (hb : Indecomp.bal 653 c = true) :
    PairsSplit.allPairs 653 (c.length + 1) c = true :=
  pairs_of_sym 653 (fun x => odd_ne x 326) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 653) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 653) = true)
    (hb : Indecomp.bal 653 c = true) : Split24.has24 653 c = true :=
  split24_of_sym 652 (fun x => odd_ne x 326) c h6 hr (sym c hr hb)

end MailletSplitN653

#print axioms MailletSplitN653.units_ok
#print axioms MailletSplitN653.sym
#print axioms MailletSplitN653.all_pairs
#print axioms MailletSplitN653.split24

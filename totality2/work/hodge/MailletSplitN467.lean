/-
  hodge/MailletSplitN467.lean — T41 (goals G529b, G526b at p = 467): balanced characters of degree 467 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg467 and hodge/MailletSplit; the units 1 ≤ t ≤ 233 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg467
import hodge.MailletSplit

namespace MailletSplitN467
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 233).all (fun t => (FermatPrime.units 467).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 467) = true) (hb : Indecomp.bal 467 c = true) : Sym 467 c :=
  sym_of_all 233 c (MailletNeg467.pairs c (inR_all 467 c hr) (bal_half 467 233 units_ok c hb))

/-- Every balanced list with entries in (0, 467) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 467) = true) (hb : Indecomp.bal 467 c = true) :
    PairsSplit.allPairs 467 (c.length + 1) c = true :=
  pairs_of_sym 467 (fun x => odd_ne x 233) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 467) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 467) = true)
    (hb : Indecomp.bal 467 c = true) : Split24.has24 467 c = true :=
  split24_of_sym 466 (fun x => odd_ne x 233) c h6 hr (sym c hr hb)

end MailletSplitN467

#print axioms MailletSplitN467.units_ok
#print axioms MailletSplitN467.sym
#print axioms MailletSplitN467.all_pairs
#print axioms MailletSplitN467.split24

/-
  hodge/MailletSplitN421.lean — T41 (goals G529b, G526b at p = 421): balanced characters of degree 421 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg421 and hodge/MailletSplit; the units 1 ≤ t ≤ 210 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg421
import hodge.MailletSplit

namespace MailletSplitN421
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 210).all (fun t => (FermatPrime.units 421).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 421) = true) (hb : Indecomp.bal 421 c = true) : Sym 421 c :=
  sym_of_all 210 c (MailletNeg421.pairs c (inR_all 421 c hr) (bal_half 421 210 units_ok c hb))

/-- Every balanced list with entries in (0, 421) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 421) = true) (hb : Indecomp.bal 421 c = true) :
    PairsSplit.allPairs 421 (c.length + 1) c = true :=
  pairs_of_sym 421 (fun x => odd_ne x 210) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 421) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 421) = true)
    (hb : Indecomp.bal 421 c = true) : Split24.has24 421 c = true :=
  split24_of_sym 420 (fun x => odd_ne x 210) c h6 hr (sym c hr hb)

end MailletSplitN421

#print axioms MailletSplitN421.units_ok
#print axioms MailletSplitN421.sym
#print axioms MailletSplitN421.all_pairs
#print axioms MailletSplitN421.split24

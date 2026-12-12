/-
  hodge/MailletSplitN683.lean — T41 (goals G529b, G526b at p = 683): balanced characters of degree 683 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg683 and hodge/MailletSplit; the units 1 ≤ t ≤ 341 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg683
import hodge.MailletSplit

namespace MailletSplitN683
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 341).all (fun t => (FermatPrime.units 683).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 683) = true) (hb : Indecomp.bal 683 c = true) : Sym 683 c :=
  sym_of_all 341 c (MailletNeg683.pairs c (inR_all 683 c hr) (bal_half 683 341 units_ok c hb))

/-- Every balanced list with entries in (0, 683) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 683) = true) (hb : Indecomp.bal 683 c = true) :
    PairsSplit.allPairs 683 (c.length + 1) c = true :=
  pairs_of_sym 683 (fun x => odd_ne x 341) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 683) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 683) = true)
    (hb : Indecomp.bal 683 c = true) : Split24.has24 683 c = true :=
  split24_of_sym 682 (fun x => odd_ne x 341) c h6 hr (sym c hr hb)

end MailletSplitN683

#print axioms MailletSplitN683.units_ok
#print axioms MailletSplitN683.sym
#print axioms MailletSplitN683.all_pairs
#print axioms MailletSplitN683.split24

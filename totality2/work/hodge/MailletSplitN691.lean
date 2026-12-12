/-
  hodge/MailletSplitN691.lean — T41 (goals G529b, G526b at p = 691): balanced characters of degree 691 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg691 and hodge/MailletSplit; the units 1 ≤ t ≤ 345 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg691
import hodge.MailletSplit

namespace MailletSplitN691
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 345).all (fun t => (FermatPrime.units 691).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 691) = true) (hb : Indecomp.bal 691 c = true) : Sym 691 c :=
  sym_of_all 345 c (MailletNeg691.pairs c (inR_all 691 c hr) (bal_half 691 345 units_ok c hb))

/-- Every balanced list with entries in (0, 691) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 691) = true) (hb : Indecomp.bal 691 c = true) :
    PairsSplit.allPairs 691 (c.length + 1) c = true :=
  pairs_of_sym 691 (fun x => odd_ne x 345) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 691) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 691) = true)
    (hb : Indecomp.bal 691 c = true) : Split24.has24 691 c = true :=
  split24_of_sym 690 (fun x => odd_ne x 345) c h6 hr (sym c hr hb)

end MailletSplitN691

#print axioms MailletSplitN691.units_ok
#print axioms MailletSplitN691.sym
#print axioms MailletSplitN691.all_pairs
#print axioms MailletSplitN691.split24

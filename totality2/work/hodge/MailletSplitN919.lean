/-
  hodge/MailletSplitN919.lean — T41 (goals G529b, G526b at p = 919): balanced characters of degree 919 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg919 and hodge/MailletSplit; the units 1 ≤ t ≤ 459 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg919
import hodge.MailletSplit

namespace MailletSplitN919
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 459).all (fun t => (FermatPrime.units 919).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 919) = true) (hb : Indecomp.bal 919 c = true) : Sym 919 c :=
  sym_of_all 459 c (MailletNeg919.pairs c (inR_all 919 c hr) (bal_half 919 459 units_ok c hb))

/-- Every balanced list with entries in (0, 919) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 919) = true) (hb : Indecomp.bal 919 c = true) :
    PairsSplit.allPairs 919 (c.length + 1) c = true :=
  pairs_of_sym 919 (fun x => odd_ne x 459) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 919) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 919) = true)
    (hb : Indecomp.bal 919 c = true) : Split24.has24 919 c = true :=
  split24_of_sym 918 (fun x => odd_ne x 459) c h6 hr (sym c hr hb)

end MailletSplitN919

#print axioms MailletSplitN919.units_ok
#print axioms MailletSplitN919.sym
#print axioms MailletSplitN919.all_pairs
#print axioms MailletSplitN919.split24

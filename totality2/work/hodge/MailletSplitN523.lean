/-
  hodge/MailletSplitN523.lean — T41 (goals G529b, G526b at p = 523): balanced characters of degree 523 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg523 and hodge/MailletSplit; the units 1 ≤ t ≤ 261 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg523
import hodge.MailletSplit

namespace MailletSplitN523
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 261).all (fun t => (FermatPrime.units 523).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 523) = true) (hb : Indecomp.bal 523 c = true) : Sym 523 c :=
  sym_of_all 261 c (MailletNeg523.pairs c (inR_all 523 c hr) (bal_half 523 261 units_ok c hb))

/-- Every balanced list with entries in (0, 523) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 523) = true) (hb : Indecomp.bal 523 c = true) :
    PairsSplit.allPairs 523 (c.length + 1) c = true :=
  pairs_of_sym 523 (fun x => odd_ne x 261) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 523) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 523) = true)
    (hb : Indecomp.bal 523 c = true) : Split24.has24 523 c = true :=
  split24_of_sym 522 (fun x => odd_ne x 261) c h6 hr (sym c hr hb)

end MailletSplitN523

#print axioms MailletSplitN523.units_ok
#print axioms MailletSplitN523.sym
#print axioms MailletSplitN523.all_pairs
#print axioms MailletSplitN523.split24

/-
  hodge/MailletSplitN487.lean — T41 (goals G529b, G526b at p = 487): balanced characters of degree 487 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg487 and hodge/MailletSplit; the units 1 ≤ t ≤ 243 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg487
import hodge.MailletSplit

namespace MailletSplitN487
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 243).all (fun t => (FermatPrime.units 487).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 487) = true) (hb : Indecomp.bal 487 c = true) : Sym 487 c :=
  sym_of_all 243 c (MailletNeg487.pairs c (inR_all 487 c hr) (bal_half 487 243 units_ok c hb))

/-- Every balanced list with entries in (0, 487) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 487) = true) (hb : Indecomp.bal 487 c = true) :
    PairsSplit.allPairs 487 (c.length + 1) c = true :=
  pairs_of_sym 487 (fun x => odd_ne x 243) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 487) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 487) = true)
    (hb : Indecomp.bal 487 c = true) : Split24.has24 487 c = true :=
  split24_of_sym 486 (fun x => odd_ne x 243) c h6 hr (sym c hr hb)

end MailletSplitN487

#print axioms MailletSplitN487.units_ok
#print axioms MailletSplitN487.sym
#print axioms MailletSplitN487.all_pairs
#print axioms MailletSplitN487.split24

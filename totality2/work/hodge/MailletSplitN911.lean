/-
  hodge/MailletSplitN911.lean — T41 (goals G529b, G526b at p = 911): balanced characters of degree 911 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg911 and hodge/MailletSplit; the units 1 ≤ t ≤ 455 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg911
import hodge.MailletSplit

namespace MailletSplitN911
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 455).all (fun t => (FermatPrime.units 911).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 911) = true) (hb : Indecomp.bal 911 c = true) : Sym 911 c :=
  sym_of_all 455 c (MailletNeg911.pairs c (inR_all 911 c hr) (bal_half 911 455 units_ok c hb))

/-- Every balanced list with entries in (0, 911) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 911) = true) (hb : Indecomp.bal 911 c = true) :
    PairsSplit.allPairs 911 (c.length + 1) c = true :=
  pairs_of_sym 911 (fun x => odd_ne x 455) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 911) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 911) = true)
    (hb : Indecomp.bal 911 c = true) : Split24.has24 911 c = true :=
  split24_of_sym 910 (fun x => odd_ne x 455) c h6 hr (sym c hr hb)

end MailletSplitN911

#print axioms MailletSplitN911.units_ok
#print axioms MailletSplitN911.sym
#print axioms MailletSplitN911.all_pairs
#print axioms MailletSplitN911.split24

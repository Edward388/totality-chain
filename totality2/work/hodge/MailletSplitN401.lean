/-
  hodge/MailletSplitN401.lean — T41 (goals G529b, G526b at p = 401): balanced characters of degree 401 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg401 and hodge/MailletSplit; the units 1 ≤ t ≤ 200 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg401
import hodge.MailletSplit

namespace MailletSplitN401
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 200).all (fun t => (FermatPrime.units 401).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 401) = true) (hb : Indecomp.bal 401 c = true) : Sym 401 c :=
  sym_of_all 200 c (MailletNeg401.pairs c (inR_all 401 c hr) (bal_half 401 200 units_ok c hb))

/-- Every balanced list with entries in (0, 401) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 401) = true) (hb : Indecomp.bal 401 c = true) :
    PairsSplit.allPairs 401 (c.length + 1) c = true :=
  pairs_of_sym 401 (fun x => odd_ne x 200) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 401) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 401) = true)
    (hb : Indecomp.bal 401 c = true) : Split24.has24 401 c = true :=
  split24_of_sym 400 (fun x => odd_ne x 200) c h6 hr (sym c hr hb)

end MailletSplitN401

#print axioms MailletSplitN401.units_ok
#print axioms MailletSplitN401.sym
#print axioms MailletSplitN401.all_pairs
#print axioms MailletSplitN401.split24

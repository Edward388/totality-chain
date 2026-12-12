/-
  hodge/MailletSplitN971.lean — T41 (goals G529b, G526b at p = 971): balanced characters of degree 971 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg971 and hodge/MailletSplit; the units 1 ≤ t ≤ 485 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg971
import hodge.MailletSplit

namespace MailletSplitN971
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 485).all (fun t => (FermatPrime.units 971).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 971) = true) (hb : Indecomp.bal 971 c = true) : Sym 971 c :=
  sym_of_all 485 c (MailletNeg971.pairs c (inR_all 971 c hr) (bal_half 971 485 units_ok c hb))

/-- Every balanced list with entries in (0, 971) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 971) = true) (hb : Indecomp.bal 971 c = true) :
    PairsSplit.allPairs 971 (c.length + 1) c = true :=
  pairs_of_sym 971 (fun x => odd_ne x 485) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 971) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 971) = true)
    (hb : Indecomp.bal 971 c = true) : Split24.has24 971 c = true :=
  split24_of_sym 970 (fun x => odd_ne x 485) c h6 hr (sym c hr hb)

end MailletSplitN971

#print axioms MailletSplitN971.units_ok
#print axioms MailletSplitN971.sym
#print axioms MailletSplitN971.all_pairs
#print axioms MailletSplitN971.split24

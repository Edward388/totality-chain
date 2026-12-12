/-
  hodge/MailletSplitN887.lean — T41 (goals G529b, G526b at p = 887): balanced characters of degree 887 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg887 and hodge/MailletSplit; the units 1 ≤ t ≤ 443 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg887
import hodge.MailletSplit

namespace MailletSplitN887
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 443).all (fun t => (FermatPrime.units 887).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 887) = true) (hb : Indecomp.bal 887 c = true) : Sym 887 c :=
  sym_of_all 443 c (MailletNeg887.pairs c (inR_all 887 c hr) (bal_half 887 443 units_ok c hb))

/-- Every balanced list with entries in (0, 887) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 887) = true) (hb : Indecomp.bal 887 c = true) :
    PairsSplit.allPairs 887 (c.length + 1) c = true :=
  pairs_of_sym 887 (fun x => odd_ne x 443) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 887) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 887) = true)
    (hb : Indecomp.bal 887 c = true) : Split24.has24 887 c = true :=
  split24_of_sym 886 (fun x => odd_ne x 443) c h6 hr (sym c hr hb)

end MailletSplitN887

#print axioms MailletSplitN887.units_ok
#print axioms MailletSplitN887.sym
#print axioms MailletSplitN887.all_pairs
#print axioms MailletSplitN887.split24

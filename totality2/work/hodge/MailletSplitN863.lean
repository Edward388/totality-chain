/-
  hodge/MailletSplitN863.lean — T41 (goals G529b, G526b at p = 863): balanced characters of degree 863 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg863 and hodge/MailletSplit; the units 1 ≤ t ≤ 431 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg863
import hodge.MailletSplit

namespace MailletSplitN863
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 431).all (fun t => (FermatPrime.units 863).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 863) = true) (hb : Indecomp.bal 863 c = true) : Sym 863 c :=
  sym_of_all 431 c (MailletNeg863.pairs c (inR_all 863 c hr) (bal_half 863 431 units_ok c hb))

/-- Every balanced list with entries in (0, 863) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 863) = true) (hb : Indecomp.bal 863 c = true) :
    PairsSplit.allPairs 863 (c.length + 1) c = true :=
  pairs_of_sym 863 (fun x => odd_ne x 431) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 863) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 863) = true)
    (hb : Indecomp.bal 863 c = true) : Split24.has24 863 c = true :=
  split24_of_sym 862 (fun x => odd_ne x 431) c h6 hr (sym c hr hb)

end MailletSplitN863

#print axioms MailletSplitN863.units_ok
#print axioms MailletSplitN863.sym
#print axioms MailletSplitN863.all_pairs
#print axioms MailletSplitN863.split24

/-
  hodge/MailletSplitN821.lean — T41 (goals G529b, G526b at p = 821): balanced characters of degree 821 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg821 and hodge/MailletSplit; the units 1 ≤ t ≤ 410 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg821
import hodge.MailletSplit

namespace MailletSplitN821
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 410).all (fun t => (FermatPrime.units 821).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 821) = true) (hb : Indecomp.bal 821 c = true) : Sym 821 c :=
  sym_of_all 410 c (MailletNeg821.pairs c (inR_all 821 c hr) (bal_half 821 410 units_ok c hb))

/-- Every balanced list with entries in (0, 821) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 821) = true) (hb : Indecomp.bal 821 c = true) :
    PairsSplit.allPairs 821 (c.length + 1) c = true :=
  pairs_of_sym 821 (fun x => odd_ne x 410) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 821) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 821) = true)
    (hb : Indecomp.bal 821 c = true) : Split24.has24 821 c = true :=
  split24_of_sym 820 (fun x => odd_ne x 410) c h6 hr (sym c hr hb)

end MailletSplitN821

#print axioms MailletSplitN821.units_ok
#print axioms MailletSplitN821.sym
#print axioms MailletSplitN821.all_pairs
#print axioms MailletSplitN821.split24

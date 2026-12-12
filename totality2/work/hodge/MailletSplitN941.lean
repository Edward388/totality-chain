/-
  hodge/MailletSplitN941.lean — T41 (goals G529b, G526b at p = 941): balanced characters of degree 941 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg941 and hodge/MailletSplit; the units 1 ≤ t ≤ 470 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg941
import hodge.MailletSplit

namespace MailletSplitN941
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 470).all (fun t => (FermatPrime.units 941).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 941) = true) (hb : Indecomp.bal 941 c = true) : Sym 941 c :=
  sym_of_all 470 c (MailletNeg941.pairs c (inR_all 941 c hr) (bal_half 941 470 units_ok c hb))

/-- Every balanced list with entries in (0, 941) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 941) = true) (hb : Indecomp.bal 941 c = true) :
    PairsSplit.allPairs 941 (c.length + 1) c = true :=
  pairs_of_sym 941 (fun x => odd_ne x 470) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 941) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 941) = true)
    (hb : Indecomp.bal 941 c = true) : Split24.has24 941 c = true :=
  split24_of_sym 940 (fun x => odd_ne x 470) c h6 hr (sym c hr hb)

end MailletSplitN941

#print axioms MailletSplitN941.units_ok
#print axioms MailletSplitN941.sym
#print axioms MailletSplitN941.all_pairs
#print axioms MailletSplitN941.split24

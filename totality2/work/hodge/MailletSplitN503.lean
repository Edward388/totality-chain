/-
  hodge/MailletSplitN503.lean — T41 (goals G529b, G526b at p = 503): balanced characters of degree 503 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg503 and hodge/MailletSplit; the units 1 ≤ t ≤ 251 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg503
import hodge.MailletSplit

namespace MailletSplitN503
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 251).all (fun t => (FermatPrime.units 503).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 503) = true) (hb : Indecomp.bal 503 c = true) : Sym 503 c :=
  sym_of_all 251 c (MailletNeg503.pairs c (inR_all 503 c hr) (bal_half 503 251 units_ok c hb))

/-- Every balanced list with entries in (0, 503) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 503) = true) (hb : Indecomp.bal 503 c = true) :
    PairsSplit.allPairs 503 (c.length + 1) c = true :=
  pairs_of_sym 503 (fun x => odd_ne x 251) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 503) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 503) = true)
    (hb : Indecomp.bal 503 c = true) : Split24.has24 503 c = true :=
  split24_of_sym 502 (fun x => odd_ne x 251) c h6 hr (sym c hr hb)

end MailletSplitN503

#print axioms MailletSplitN503.units_ok
#print axioms MailletSplitN503.sym
#print axioms MailletSplitN503.all_pairs
#print axioms MailletSplitN503.split24

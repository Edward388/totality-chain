/-
  hodge/MailletSplitN409.lean — T41 (goals G529b, G526b at p = 409): balanced characters of degree 409 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg409 and hodge/MailletSplit; the units 1 ≤ t ≤ 204 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg409
import hodge.MailletSplit

namespace MailletSplitN409
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 204).all (fun t => (FermatPrime.units 409).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 409) = true) (hb : Indecomp.bal 409 c = true) : Sym 409 c :=
  sym_of_all 204 c (MailletNeg409.pairs c (inR_all 409 c hr) (bal_half 409 204 units_ok c hb))

/-- Every balanced list with entries in (0, 409) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 409) = true) (hb : Indecomp.bal 409 c = true) :
    PairsSplit.allPairs 409 (c.length + 1) c = true :=
  pairs_of_sym 409 (fun x => odd_ne x 204) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 409) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 409) = true)
    (hb : Indecomp.bal 409 c = true) : Split24.has24 409 c = true :=
  split24_of_sym 408 (fun x => odd_ne x 204) c h6 hr (sym c hr hb)

end MailletSplitN409

#print axioms MailletSplitN409.units_ok
#print axioms MailletSplitN409.sym
#print axioms MailletSplitN409.all_pairs
#print axioms MailletSplitN409.split24

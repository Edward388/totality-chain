/-
  hodge/MailletSplitN431.lean — T41 (goals G529b, G526b at p = 431): balanced characters of degree 431 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg431 and hodge/MailletSplit; the units 1 ≤ t ≤ 215 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg431
import hodge.MailletSplit

namespace MailletSplitN431
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 215).all (fun t => (FermatPrime.units 431).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 431) = true) (hb : Indecomp.bal 431 c = true) : Sym 431 c :=
  sym_of_all 215 c (MailletNeg431.pairs c (inR_all 431 c hr) (bal_half 431 215 units_ok c hb))

/-- Every balanced list with entries in (0, 431) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 431) = true) (hb : Indecomp.bal 431 c = true) :
    PairsSplit.allPairs 431 (c.length + 1) c = true :=
  pairs_of_sym 431 (fun x => odd_ne x 215) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 431) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 431) = true)
    (hb : Indecomp.bal 431 c = true) : Split24.has24 431 c = true :=
  split24_of_sym 430 (fun x => odd_ne x 215) c h6 hr (sym c hr hb)

end MailletSplitN431

#print axioms MailletSplitN431.units_ok
#print axioms MailletSplitN431.sym
#print axioms MailletSplitN431.all_pairs
#print axioms MailletSplitN431.split24

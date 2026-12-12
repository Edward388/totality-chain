/-
  hodge/MailletSplitN439.lean — T41 (goals G529b, G526b at p = 439): balanced characters of degree 439 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg439 and hodge/MailletSplit; the units 1 ≤ t ≤ 219 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg439
import hodge.MailletSplit

namespace MailletSplitN439
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 219).all (fun t => (FermatPrime.units 439).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 439) = true) (hb : Indecomp.bal 439 c = true) : Sym 439 c :=
  sym_of_all 219 c (MailletNeg439.pairs c (inR_all 439 c hr) (bal_half 439 219 units_ok c hb))

/-- Every balanced list with entries in (0, 439) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 439) = true) (hb : Indecomp.bal 439 c = true) :
    PairsSplit.allPairs 439 (c.length + 1) c = true :=
  pairs_of_sym 439 (fun x => odd_ne x 219) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 439) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 439) = true)
    (hb : Indecomp.bal 439 c = true) : Split24.has24 439 c = true :=
  split24_of_sym 438 (fun x => odd_ne x 219) c h6 hr (sym c hr hb)

end MailletSplitN439

#print axioms MailletSplitN439.units_ok
#print axioms MailletSplitN439.sym
#print axioms MailletSplitN439.all_pairs
#print axioms MailletSplitN439.split24

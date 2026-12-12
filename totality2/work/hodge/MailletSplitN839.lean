/-
  hodge/MailletSplitN839.lean — T41 (goals G529b, G526b at p = 839): balanced characters of degree 839 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg839 and hodge/MailletSplit; the units 1 ≤ t ≤ 419 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg839
import hodge.MailletSplit

namespace MailletSplitN839
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 419).all (fun t => (FermatPrime.units 839).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 839) = true) (hb : Indecomp.bal 839 c = true) : Sym 839 c :=
  sym_of_all 419 c (MailletNeg839.pairs c (inR_all 839 c hr) (bal_half 839 419 units_ok c hb))

/-- Every balanced list with entries in (0, 839) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 839) = true) (hb : Indecomp.bal 839 c = true) :
    PairsSplit.allPairs 839 (c.length + 1) c = true :=
  pairs_of_sym 839 (fun x => odd_ne x 419) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 839) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 839) = true)
    (hb : Indecomp.bal 839 c = true) : Split24.has24 839 c = true :=
  split24_of_sym 838 (fun x => odd_ne x 419) c h6 hr (sym c hr hb)

end MailletSplitN839

#print axioms MailletSplitN839.units_ok
#print axioms MailletSplitN839.sym
#print axioms MailletSplitN839.all_pairs
#print axioms MailletSplitN839.split24

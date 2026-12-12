/-
  hodge/MailletSplitN761.lean — T41 (goals G529b, G526b at p = 761): balanced characters of degree 761 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg761 and hodge/MailletSplit; the units 1 ≤ t ≤ 380 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg761
import hodge.MailletSplit

namespace MailletSplitN761
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 380).all (fun t => (FermatPrime.units 761).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 761) = true) (hb : Indecomp.bal 761 c = true) : Sym 761 c :=
  sym_of_all 380 c (MailletNeg761.pairs c (inR_all 761 c hr) (bal_half 761 380 units_ok c hb))

/-- Every balanced list with entries in (0, 761) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 761) = true) (hb : Indecomp.bal 761 c = true) :
    PairsSplit.allPairs 761 (c.length + 1) c = true :=
  pairs_of_sym 761 (fun x => odd_ne x 380) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 761) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 761) = true)
    (hb : Indecomp.bal 761 c = true) : Split24.has24 761 c = true :=
  split24_of_sym 760 (fun x => odd_ne x 380) c h6 hr (sym c hr hb)

end MailletSplitN761

#print axioms MailletSplitN761.units_ok
#print axioms MailletSplitN761.sym
#print axioms MailletSplitN761.all_pairs
#print axioms MailletSplitN761.split24

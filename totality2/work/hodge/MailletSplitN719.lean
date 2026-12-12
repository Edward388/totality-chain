/-
  hodge/MailletSplitN719.lean — T41 (goals G529b, G526b at p = 719): balanced characters of degree 719 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg719 and hodge/MailletSplit; the units 1 ≤ t ≤ 359 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg719
import hodge.MailletSplit

namespace MailletSplitN719
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 359).all (fun t => (FermatPrime.units 719).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 719) = true) (hb : Indecomp.bal 719 c = true) : Sym 719 c :=
  sym_of_all 359 c (MailletNeg719.pairs c (inR_all 719 c hr) (bal_half 719 359 units_ok c hb))

/-- Every balanced list with entries in (0, 719) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 719) = true) (hb : Indecomp.bal 719 c = true) :
    PairsSplit.allPairs 719 (c.length + 1) c = true :=
  pairs_of_sym 719 (fun x => odd_ne x 359) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 719) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 719) = true)
    (hb : Indecomp.bal 719 c = true) : Split24.has24 719 c = true :=
  split24_of_sym 718 (fun x => odd_ne x 359) c h6 hr (sym c hr hb)

end MailletSplitN719

#print axioms MailletSplitN719.units_ok
#print axioms MailletSplitN719.sym
#print axioms MailletSplitN719.all_pairs
#print axioms MailletSplitN719.split24

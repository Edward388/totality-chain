/-
  hodge/MailletSplitP3.lean — T41 (goals G529b, G526b at p = 3): balanced characters of degree 3 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert3 and hodge/MailletSplit; the units 1 ≤ t ≤ 1 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert3
import hodge.MailletSplit

namespace MailletSplitP3
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 1).all (fun t => (FermatPrime.units 3).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 3) = true) (hb : Indecomp.bal 3 c = true) : Sym 3 c :=
  sym_of_all 1 c (MailletCert3.pairs c (inR_all 3 c hr) (bal_half 3 1 units_ok c hb))

/-- Every balanced list with entries in (0, 3) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 3) = true) (hb : Indecomp.bal 3 c = true) :
    PairsSplit.allPairs 3 (c.length + 1) c = true :=
  pairs_of_sym 3 (fun x => odd_ne x 1) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 3) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 3) = true)
    (hb : Indecomp.bal 3 c = true) : Split24.has24 3 c = true :=
  split24_of_sym 2 (fun x => odd_ne x 1) c h6 hr (sym c hr hb)

end MailletSplitP3

#print axioms MailletSplitP3.units_ok
#print axioms MailletSplitP3.all_pairs
#print axioms MailletSplitP3.split24

/-
  hodge/MailletSplitP11.lean — T41 (goals G529b, G526b at p = 11): balanced characters of degree 11 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert11 and hodge/MailletSplit; the units 1 ≤ t ≤ 5 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert11
import hodge.MailletSplit

namespace MailletSplitP11
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 5).all (fun t => (FermatPrime.units 11).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 11) = true) (hb : Indecomp.bal 11 c = true) : Sym 11 c :=
  sym_of_all 5 c (MailletCert11.pairs c (inR_all 11 c hr) (bal_half 11 5 units_ok c hb))

/-- Every balanced list with entries in (0, 11) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 11) = true) (hb : Indecomp.bal 11 c = true) :
    PairsSplit.allPairs 11 (c.length + 1) c = true :=
  pairs_of_sym 11 (fun x => odd_ne x 5) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 11) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 11) = true)
    (hb : Indecomp.bal 11 c = true) : Split24.has24 11 c = true :=
  split24_of_sym 10 (fun x => odd_ne x 5) c h6 hr (sym c hr hb)

end MailletSplitP11

#print axioms MailletSplitP11.units_ok
#print axioms MailletSplitP11.all_pairs
#print axioms MailletSplitP11.split24

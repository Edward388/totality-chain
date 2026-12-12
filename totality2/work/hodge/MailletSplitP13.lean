/-
  hodge/MailletSplitP13.lean — T41 (goals G529b, G526b at p = 13): balanced characters of degree 13 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert13 and hodge/MailletSplit; the units 1 ≤ t ≤ 6 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert13
import hodge.MailletSplit

namespace MailletSplitP13
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 6).all (fun t => (FermatPrime.units 13).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 13) = true) (hb : Indecomp.bal 13 c = true) : Sym 13 c :=
  sym_of_all 6 c (MailletCert13.pairs c (inR_all 13 c hr) (bal_half 13 6 units_ok c hb))

/-- Every balanced list with entries in (0, 13) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 13) = true) (hb : Indecomp.bal 13 c = true) :
    PairsSplit.allPairs 13 (c.length + 1) c = true :=
  pairs_of_sym 13 (fun x => odd_ne x 6) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 13) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 13) = true)
    (hb : Indecomp.bal 13 c = true) : Split24.has24 13 c = true :=
  split24_of_sym 12 (fun x => odd_ne x 6) c h6 hr (sym c hr hb)

end MailletSplitP13

#print axioms MailletSplitP13.units_ok
#print axioms MailletSplitP13.all_pairs
#print axioms MailletSplitP13.split24

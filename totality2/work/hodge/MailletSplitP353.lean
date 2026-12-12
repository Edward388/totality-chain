/-
  hodge/MailletSplitP353.lean — T41 (goals G529b, G526b at p = 353): balanced characters of degree 353 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert353 and hodge/MailletSplit; the units 1 ≤ t ≤ 176 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert353
import hodge.MailletSplit

namespace MailletSplitP353
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 176).all (fun t => (FermatPrime.units 353).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 353) = true) (hb : Indecomp.bal 353 c = true) : Sym 353 c :=
  sym_of_all 176 c (MailletCert353.pairs c (inR_all 353 c hr) (bal_half 353 176 units_ok c hb))

/-- Every balanced list with entries in (0, 353) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 353) = true) (hb : Indecomp.bal 353 c = true) :
    PairsSplit.allPairs 353 (c.length + 1) c = true :=
  pairs_of_sym 353 (fun x => odd_ne x 176) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 353) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 353) = true)
    (hb : Indecomp.bal 353 c = true) : Split24.has24 353 c = true :=
  split24_of_sym 352 (fun x => odd_ne x 176) c h6 hr (sym c hr hb)

end MailletSplitP353

#print axioms MailletSplitP353.units_ok
#print axioms MailletSplitP353.all_pairs
#print axioms MailletSplitP353.split24

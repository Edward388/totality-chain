/-
  hodge/MailletSplitP43.lean — T41 (goals G529b, G526b at p = 43): balanced characters of degree 43 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert43 and hodge/MailletSplit; the units 1 ≤ t ≤ 21 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert43
import hodge.MailletSplit

namespace MailletSplitP43
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 21).all (fun t => (FermatPrime.units 43).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 43) = true) (hb : Indecomp.bal 43 c = true) : Sym 43 c :=
  sym_of_all 21 c (MailletCert43.pairs c (inR_all 43 c hr) (bal_half 43 21 units_ok c hb))

/-- Every balanced list with entries in (0, 43) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 43) = true) (hb : Indecomp.bal 43 c = true) :
    PairsSplit.allPairs 43 (c.length + 1) c = true :=
  pairs_of_sym 43 (fun x => odd_ne x 21) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 43) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 43) = true)
    (hb : Indecomp.bal 43 c = true) : Split24.has24 43 c = true :=
  split24_of_sym 42 (fun x => odd_ne x 21) c h6 hr (sym c hr hb)

end MailletSplitP43

#print axioms MailletSplitP43.units_ok
#print axioms MailletSplitP43.all_pairs
#print axioms MailletSplitP43.split24

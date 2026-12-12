/-
  hodge/MailletSplitP137.lean — T41 (goals G529b, G526b at p = 137): balanced characters of degree 137 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert137 and hodge/MailletSplit; the units 1 ≤ t ≤ 68 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert137
import hodge.MailletSplit

namespace MailletSplitP137
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 68).all (fun t => (FermatPrime.units 137).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 137) = true) (hb : Indecomp.bal 137 c = true) : Sym 137 c :=
  sym_of_all 68 c (MailletCert137.pairs c (inR_all 137 c hr) (bal_half 137 68 units_ok c hb))

/-- Every balanced list with entries in (0, 137) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 137) = true) (hb : Indecomp.bal 137 c = true) :
    PairsSplit.allPairs 137 (c.length + 1) c = true :=
  pairs_of_sym 137 (fun x => odd_ne x 68) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 137) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 137) = true)
    (hb : Indecomp.bal 137 c = true) : Split24.has24 137 c = true :=
  split24_of_sym 136 (fun x => odd_ne x 68) c h6 hr (sym c hr hb)

end MailletSplitP137

#print axioms MailletSplitP137.units_ok
#print axioms MailletSplitP137.all_pairs
#print axioms MailletSplitP137.split24

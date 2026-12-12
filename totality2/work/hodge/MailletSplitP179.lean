/-
  hodge/MailletSplitP179.lean — T41 (goals G529b, G526b at p = 179): balanced characters of degree 179 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert179 and hodge/MailletSplit; the units 1 ≤ t ≤ 89 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert179
import hodge.MailletSplit

namespace MailletSplitP179
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 89).all (fun t => (FermatPrime.units 179).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 179) = true) (hb : Indecomp.bal 179 c = true) : Sym 179 c :=
  sym_of_all 89 c (MailletCert179.pairs c (inR_all 179 c hr) (bal_half 179 89 units_ok c hb))

/-- Every balanced list with entries in (0, 179) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 179) = true) (hb : Indecomp.bal 179 c = true) :
    PairsSplit.allPairs 179 (c.length + 1) c = true :=
  pairs_of_sym 179 (fun x => odd_ne x 89) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 179) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 179) = true)
    (hb : Indecomp.bal 179 c = true) : Split24.has24 179 c = true :=
  split24_of_sym 178 (fun x => odd_ne x 89) c h6 hr (sym c hr hb)

end MailletSplitP179

#print axioms MailletSplitP179.units_ok
#print axioms MailletSplitP179.all_pairs
#print axioms MailletSplitP179.split24

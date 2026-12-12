/-
  hodge/MailletSplitP233.lean — T41 (goals G529b, G526b at p = 233): balanced characters of degree 233 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert233 and hodge/MailletSplit; the units 1 ≤ t ≤ 116 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert233
import hodge.MailletSplit

namespace MailletSplitP233
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 116).all (fun t => (FermatPrime.units 233).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 233) = true) (hb : Indecomp.bal 233 c = true) : Sym 233 c :=
  sym_of_all 116 c (MailletCert233.pairs c (inR_all 233 c hr) (bal_half 233 116 units_ok c hb))

/-- Every balanced list with entries in (0, 233) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 233) = true) (hb : Indecomp.bal 233 c = true) :
    PairsSplit.allPairs 233 (c.length + 1) c = true :=
  pairs_of_sym 233 (fun x => odd_ne x 116) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 233) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 233) = true)
    (hb : Indecomp.bal 233 c = true) : Split24.has24 233 c = true :=
  split24_of_sym 232 (fun x => odd_ne x 116) c h6 hr (sym c hr hb)

end MailletSplitP233

#print axioms MailletSplitP233.units_ok
#print axioms MailletSplitP233.all_pairs
#print axioms MailletSplitP233.split24

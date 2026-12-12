/-
  hodge/MailletSplitP337.lean — T41 (goals G529b, G526b at p = 337): balanced characters of degree 337 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert337 and hodge/MailletSplit; the units 1 ≤ t ≤ 168 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert337
import hodge.MailletSplit

namespace MailletSplitP337
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 168).all (fun t => (FermatPrime.units 337).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 337) = true) (hb : Indecomp.bal 337 c = true) : Sym 337 c :=
  sym_of_all 168 c (MailletCert337.pairs c (inR_all 337 c hr) (bal_half 337 168 units_ok c hb))

/-- Every balanced list with entries in (0, 337) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 337) = true) (hb : Indecomp.bal 337 c = true) :
    PairsSplit.allPairs 337 (c.length + 1) c = true :=
  pairs_of_sym 337 (fun x => odd_ne x 168) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 337) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 337) = true)
    (hb : Indecomp.bal 337 c = true) : Split24.has24 337 c = true :=
  split24_of_sym 336 (fun x => odd_ne x 168) c h6 hr (sym c hr hb)

end MailletSplitP337

#print axioms MailletSplitP337.units_ok
#print axioms MailletSplitP337.all_pairs
#print axioms MailletSplitP337.split24

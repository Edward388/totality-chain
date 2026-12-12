/-
  hodge/MailletSplitP239.lean — T41 (goals G529b, G526b at p = 239): balanced characters of degree 239 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert239 and hodge/MailletSplit; the units 1 ≤ t ≤ 119 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert239
import hodge.MailletSplit

namespace MailletSplitP239
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 119).all (fun t => (FermatPrime.units 239).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 239) = true) (hb : Indecomp.bal 239 c = true) : Sym 239 c :=
  sym_of_all 119 c (MailletCert239.pairs c (inR_all 239 c hr) (bal_half 239 119 units_ok c hb))

/-- Every balanced list with entries in (0, 239) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 239) = true) (hb : Indecomp.bal 239 c = true) :
    PairsSplit.allPairs 239 (c.length + 1) c = true :=
  pairs_of_sym 239 (fun x => odd_ne x 119) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 239) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 239) = true)
    (hb : Indecomp.bal 239 c = true) : Split24.has24 239 c = true :=
  split24_of_sym 238 (fun x => odd_ne x 119) c h6 hr (sym c hr hb)

end MailletSplitP239

#print axioms MailletSplitP239.units_ok
#print axioms MailletSplitP239.all_pairs
#print axioms MailletSplitP239.split24

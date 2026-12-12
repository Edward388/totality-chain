/-
  hodge/MailletSplitP269.lean — T41 (goals G529b, G526b at p = 269): balanced characters of degree 269 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert269 and hodge/MailletSplit; the units 1 ≤ t ≤ 134 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert269
import hodge.MailletSplit

namespace MailletSplitP269
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 134).all (fun t => (FermatPrime.units 269).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 269) = true) (hb : Indecomp.bal 269 c = true) : Sym 269 c :=
  sym_of_all 134 c (MailletCert269.pairs c (inR_all 269 c hr) (bal_half 269 134 units_ok c hb))

/-- Every balanced list with entries in (0, 269) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 269) = true) (hb : Indecomp.bal 269 c = true) :
    PairsSplit.allPairs 269 (c.length + 1) c = true :=
  pairs_of_sym 269 (fun x => odd_ne x 134) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 269) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 269) = true)
    (hb : Indecomp.bal 269 c = true) : Split24.has24 269 c = true :=
  split24_of_sym 268 (fun x => odd_ne x 134) c h6 hr (sym c hr hb)

end MailletSplitP269

#print axioms MailletSplitP269.units_ok
#print axioms MailletSplitP269.all_pairs
#print axioms MailletSplitP269.split24

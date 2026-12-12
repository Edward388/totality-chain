/-
  hodge/MailletSplitP113.lean — T41 (goals G529b, G526b at p = 113): balanced characters of degree 113 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert113 and hodge/MailletSplit; the units 1 ≤ t ≤ 56 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert113
import hodge.MailletSplit

namespace MailletSplitP113
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 56).all (fun t => (FermatPrime.units 113).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 113) = true) (hb : Indecomp.bal 113 c = true) : Sym 113 c :=
  sym_of_all 56 c (MailletCert113.pairs c (inR_all 113 c hr) (bal_half 113 56 units_ok c hb))

/-- Every balanced list with entries in (0, 113) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 113) = true) (hb : Indecomp.bal 113 c = true) :
    PairsSplit.allPairs 113 (c.length + 1) c = true :=
  pairs_of_sym 113 (fun x => odd_ne x 56) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 113) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 113) = true)
    (hb : Indecomp.bal 113 c = true) : Split24.has24 113 c = true :=
  split24_of_sym 112 (fun x => odd_ne x 56) c h6 hr (sym c hr hb)

end MailletSplitP113

#print axioms MailletSplitP113.units_ok
#print axioms MailletSplitP113.all_pairs
#print axioms MailletSplitP113.split24

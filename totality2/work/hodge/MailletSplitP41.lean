/-
  hodge/MailletSplitP41.lean — T41 (goals G529b, G526b at p = 41): balanced characters of degree 41 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert41 and hodge/MailletSplit; the units 1 ≤ t ≤ 20 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert41
import hodge.MailletSplit

namespace MailletSplitP41
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 20).all (fun t => (FermatPrime.units 41).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 41) = true) (hb : Indecomp.bal 41 c = true) : Sym 41 c :=
  sym_of_all 20 c (MailletCert41.pairs c (inR_all 41 c hr) (bal_half 41 20 units_ok c hb))

/-- Every balanced list with entries in (0, 41) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 41) = true) (hb : Indecomp.bal 41 c = true) :
    PairsSplit.allPairs 41 (c.length + 1) c = true :=
  pairs_of_sym 41 (fun x => odd_ne x 20) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 41) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 41) = true)
    (hb : Indecomp.bal 41 c = true) : Split24.has24 41 c = true :=
  split24_of_sym 40 (fun x => odd_ne x 20) c h6 hr (sym c hr hb)

end MailletSplitP41

#print axioms MailletSplitP41.units_ok
#print axioms MailletSplitP41.all_pairs
#print axioms MailletSplitP41.split24

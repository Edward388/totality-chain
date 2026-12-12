/-
  hodge/MailletSplitP7.lean — T41 (goals G529b, G526b at p = 7): balanced characters of degree 7 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert7 and hodge/MailletSplit; the units 1 ≤ t ≤ 3 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert7
import hodge.MailletSplit

namespace MailletSplitP7
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 3).all (fun t => (FermatPrime.units 7).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 7) = true) (hb : Indecomp.bal 7 c = true) : Sym 7 c :=
  sym_of_all 3 c (MailletCert7.pairs c (inR_all 7 c hr) (bal_half 7 3 units_ok c hb))

/-- Every balanced list with entries in (0, 7) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 7) = true) (hb : Indecomp.bal 7 c = true) :
    PairsSplit.allPairs 7 (c.length + 1) c = true :=
  pairs_of_sym 7 (fun x => odd_ne x 3) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 7) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 7) = true)
    (hb : Indecomp.bal 7 c = true) : Split24.has24 7 c = true :=
  split24_of_sym 6 (fun x => odd_ne x 3) c h6 hr (sym c hr hb)

end MailletSplitP7

#print axioms MailletSplitP7.units_ok
#print axioms MailletSplitP7.all_pairs
#print axioms MailletSplitP7.split24

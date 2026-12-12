/-
  hodge/MailletSplitP5.lean — T41 (goals G529b, G526b at p = 5): balanced characters of degree 5 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert5 and hodge/MailletSplit; the units 1 ≤ t ≤ 2 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert5
import hodge.MailletSplit

namespace MailletSplitP5
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 2).all (fun t => (FermatPrime.units 5).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 5) = true) (hb : Indecomp.bal 5 c = true) : Sym 5 c :=
  sym_of_all 2 c (MailletCert5.pairs c (inR_all 5 c hr) (bal_half 5 2 units_ok c hb))

/-- Every balanced list with entries in (0, 5) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 5) = true) (hb : Indecomp.bal 5 c = true) :
    PairsSplit.allPairs 5 (c.length + 1) c = true :=
  pairs_of_sym 5 (fun x => odd_ne x 2) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 5) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 5) = true)
    (hb : Indecomp.bal 5 c = true) : Split24.has24 5 c = true :=
  split24_of_sym 4 (fun x => odd_ne x 2) c h6 hr (sym c hr hb)

end MailletSplitP5

#print axioms MailletSplitP5.units_ok
#print axioms MailletSplitP5.all_pairs
#print axioms MailletSplitP5.split24

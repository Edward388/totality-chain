/-
  hodge/MailletSplitP79.lean — T41 (goals G529b, G526b at p = 79): balanced characters of degree 79 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert79 and hodge/MailletSplit; the units 1 ≤ t ≤ 39 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert79
import hodge.MailletSplit

namespace MailletSplitP79
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 39).all (fun t => (FermatPrime.units 79).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 79) = true) (hb : Indecomp.bal 79 c = true) : Sym 79 c :=
  sym_of_all 39 c (MailletCert79.pairs c (inR_all 79 c hr) (bal_half 79 39 units_ok c hb))

/-- Every balanced list with entries in (0, 79) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 79) = true) (hb : Indecomp.bal 79 c = true) :
    PairsSplit.allPairs 79 (c.length + 1) c = true :=
  pairs_of_sym 79 (fun x => odd_ne x 39) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 79) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 79) = true)
    (hb : Indecomp.bal 79 c = true) : Split24.has24 79 c = true :=
  split24_of_sym 78 (fun x => odd_ne x 39) c h6 hr (sym c hr hb)

end MailletSplitP79

#print axioms MailletSplitP79.units_ok
#print axioms MailletSplitP79.all_pairs
#print axioms MailletSplitP79.split24

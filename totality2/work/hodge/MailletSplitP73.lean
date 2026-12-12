/-
  hodge/MailletSplitP73.lean — T41 (goals G529b, G526b at p = 73): balanced characters of degree 73 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert73 and hodge/MailletSplit; the units 1 ≤ t ≤ 36 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert73
import hodge.MailletSplit

namespace MailletSplitP73
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 36).all (fun t => (FermatPrime.units 73).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 73) = true) (hb : Indecomp.bal 73 c = true) : Sym 73 c :=
  sym_of_all 36 c (MailletCert73.pairs c (inR_all 73 c hr) (bal_half 73 36 units_ok c hb))

/-- Every balanced list with entries in (0, 73) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 73) = true) (hb : Indecomp.bal 73 c = true) :
    PairsSplit.allPairs 73 (c.length + 1) c = true :=
  pairs_of_sym 73 (fun x => odd_ne x 36) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 73) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 73) = true)
    (hb : Indecomp.bal 73 c = true) : Split24.has24 73 c = true :=
  split24_of_sym 72 (fun x => odd_ne x 36) c h6 hr (sym c hr hb)

end MailletSplitP73

#print axioms MailletSplitP73.units_ok
#print axioms MailletSplitP73.all_pairs
#print axioms MailletSplitP73.split24

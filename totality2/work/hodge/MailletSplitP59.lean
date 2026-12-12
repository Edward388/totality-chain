/-
  hodge/MailletSplitP59.lean — T41 (goals G529b, G526b at p = 59): balanced characters of degree 59 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert59 and hodge/MailletSplit; the units 1 ≤ t ≤ 29 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert59
import hodge.MailletSplit

namespace MailletSplitP59
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 29).all (fun t => (FermatPrime.units 59).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 59) = true) (hb : Indecomp.bal 59 c = true) : Sym 59 c :=
  sym_of_all 29 c (MailletCert59.pairs c (inR_all 59 c hr) (bal_half 59 29 units_ok c hb))

/-- Every balanced list with entries in (0, 59) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 59) = true) (hb : Indecomp.bal 59 c = true) :
    PairsSplit.allPairs 59 (c.length + 1) c = true :=
  pairs_of_sym 59 (fun x => odd_ne x 29) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 59) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 59) = true)
    (hb : Indecomp.bal 59 c = true) : Split24.has24 59 c = true :=
  split24_of_sym 58 (fun x => odd_ne x 29) c h6 hr (sym c hr hb)

end MailletSplitP59

#print axioms MailletSplitP59.units_ok
#print axioms MailletSplitP59.all_pairs
#print axioms MailletSplitP59.split24

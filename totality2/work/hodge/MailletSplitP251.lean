/-
  hodge/MailletSplitP251.lean — T41 (goals G529b, G526b at p = 251): balanced characters of degree 251 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert251 and hodge/MailletSplit; the units 1 ≤ t ≤ 125 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert251
import hodge.MailletSplit

namespace MailletSplitP251
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 125).all (fun t => (FermatPrime.units 251).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 251) = true) (hb : Indecomp.bal 251 c = true) : Sym 251 c :=
  sym_of_all 125 c (MailletCert251.pairs c (inR_all 251 c hr) (bal_half 251 125 units_ok c hb))

/-- Every balanced list with entries in (0, 251) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 251) = true) (hb : Indecomp.bal 251 c = true) :
    PairsSplit.allPairs 251 (c.length + 1) c = true :=
  pairs_of_sym 251 (fun x => odd_ne x 125) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 251) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 251) = true)
    (hb : Indecomp.bal 251 c = true) : Split24.has24 251 c = true :=
  split24_of_sym 250 (fun x => odd_ne x 125) c h6 hr (sym c hr hb)

end MailletSplitP251

#print axioms MailletSplitP251.units_ok
#print axioms MailletSplitP251.all_pairs
#print axioms MailletSplitP251.split24

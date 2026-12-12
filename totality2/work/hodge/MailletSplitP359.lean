/-
  hodge/MailletSplitP359.lean — T41 (goals G529b, G526b at p = 359): balanced characters of degree 359 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert359 and hodge/MailletSplit; the units 1 ≤ t ≤ 179 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert359
import hodge.MailletSplit

namespace MailletSplitP359
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 179).all (fun t => (FermatPrime.units 359).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 359) = true) (hb : Indecomp.bal 359 c = true) : Sym 359 c :=
  sym_of_all 179 c (MailletCert359.pairs c (inR_all 359 c hr) (bal_half 359 179 units_ok c hb))

/-- Every balanced list with entries in (0, 359) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 359) = true) (hb : Indecomp.bal 359 c = true) :
    PairsSplit.allPairs 359 (c.length + 1) c = true :=
  pairs_of_sym 359 (fun x => odd_ne x 179) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 359) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 359) = true)
    (hb : Indecomp.bal 359 c = true) : Split24.has24 359 c = true :=
  split24_of_sym 358 (fun x => odd_ne x 179) c h6 hr (sym c hr hb)

end MailletSplitP359

#print axioms MailletSplitP359.units_ok
#print axioms MailletSplitP359.all_pairs
#print axioms MailletSplitP359.split24

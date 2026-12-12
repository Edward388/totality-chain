/-
  hodge/MailletSplitP367.lean — T41 (goals G529b, G526b at p = 367): balanced characters of degree 367 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert367 and hodge/MailletSplit; the units 1 ≤ t ≤ 183 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert367
import hodge.MailletSplit

namespace MailletSplitP367
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 183).all (fun t => (FermatPrime.units 367).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 367) = true) (hb : Indecomp.bal 367 c = true) : Sym 367 c :=
  sym_of_all 183 c (MailletCert367.pairs c (inR_all 367 c hr) (bal_half 367 183 units_ok c hb))

/-- Every balanced list with entries in (0, 367) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 367) = true) (hb : Indecomp.bal 367 c = true) :
    PairsSplit.allPairs 367 (c.length + 1) c = true :=
  pairs_of_sym 367 (fun x => odd_ne x 183) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 367) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 367) = true)
    (hb : Indecomp.bal 367 c = true) : Split24.has24 367 c = true :=
  split24_of_sym 366 (fun x => odd_ne x 183) c h6 hr (sym c hr hb)

end MailletSplitP367

#print axioms MailletSplitP367.units_ok
#print axioms MailletSplitP367.all_pairs
#print axioms MailletSplitP367.split24

/-
  hodge/MailletSplitP199.lean — T41 (goals G529b, G526b at p = 199): balanced characters of degree 199 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert199 and hodge/MailletSplit; the units 1 ≤ t ≤ 99 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert199
import hodge.MailletSplit

namespace MailletSplitP199
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 99).all (fun t => (FermatPrime.units 199).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 199) = true) (hb : Indecomp.bal 199 c = true) : Sym 199 c :=
  sym_of_all 99 c (MailletCert199.pairs c (inR_all 199 c hr) (bal_half 199 99 units_ok c hb))

/-- Every balanced list with entries in (0, 199) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 199) = true) (hb : Indecomp.bal 199 c = true) :
    PairsSplit.allPairs 199 (c.length + 1) c = true :=
  pairs_of_sym 199 (fun x => odd_ne x 99) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 199) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 199) = true)
    (hb : Indecomp.bal 199 c = true) : Split24.has24 199 c = true :=
  split24_of_sym 198 (fun x => odd_ne x 99) c h6 hr (sym c hr hb)

end MailletSplitP199

#print axioms MailletSplitP199.units_ok
#print axioms MailletSplitP199.all_pairs
#print axioms MailletSplitP199.split24

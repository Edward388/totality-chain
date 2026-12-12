/-
  hodge/MailletSplitP313.lean — T41 (goals G529b, G526b at p = 313): balanced characters of degree 313 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert313 and hodge/MailletSplit; the units 1 ≤ t ≤ 156 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert313
import hodge.MailletSplit

namespace MailletSplitP313
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 156).all (fun t => (FermatPrime.units 313).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 313) = true) (hb : Indecomp.bal 313 c = true) : Sym 313 c :=
  sym_of_all 156 c (MailletCert313.pairs c (inR_all 313 c hr) (bal_half 313 156 units_ok c hb))

/-- Every balanced list with entries in (0, 313) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 313) = true) (hb : Indecomp.bal 313 c = true) :
    PairsSplit.allPairs 313 (c.length + 1) c = true :=
  pairs_of_sym 313 (fun x => odd_ne x 156) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 313) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 313) = true)
    (hb : Indecomp.bal 313 c = true) : Split24.has24 313 c = true :=
  split24_of_sym 312 (fun x => odd_ne x 156) c h6 hr (sym c hr hb)

end MailletSplitP313

#print axioms MailletSplitP313.units_ok
#print axioms MailletSplitP313.all_pairs
#print axioms MailletSplitP313.split24

/-
  hodge/MailletSplitP19.lean — T41 (goals G529b, G526b at p = 19): balanced characters of degree 19 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert19 and hodge/MailletSplit; the units 1 ≤ t ≤ 9 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert19
import hodge.MailletSplit

namespace MailletSplitP19
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 9).all (fun t => (FermatPrime.units 19).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 19) = true) (hb : Indecomp.bal 19 c = true) : Sym 19 c :=
  sym_of_all 9 c (MailletCert19.pairs c (inR_all 19 c hr) (bal_half 19 9 units_ok c hb))

/-- Every balanced list with entries in (0, 19) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 19) = true) (hb : Indecomp.bal 19 c = true) :
    PairsSplit.allPairs 19 (c.length + 1) c = true :=
  pairs_of_sym 19 (fun x => odd_ne x 9) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 19) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 19) = true)
    (hb : Indecomp.bal 19 c = true) : Split24.has24 19 c = true :=
  split24_of_sym 18 (fun x => odd_ne x 9) c h6 hr (sym c hr hb)

end MailletSplitP19

#print axioms MailletSplitP19.units_ok
#print axioms MailletSplitP19.all_pairs
#print axioms MailletSplitP19.split24

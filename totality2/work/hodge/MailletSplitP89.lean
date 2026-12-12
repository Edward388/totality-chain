/-
  hodge/MailletSplitP89.lean — T41 (goals G529b, G526b at p = 89): balanced characters of degree 89 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert89 and hodge/MailletSplit; the units 1 ≤ t ≤ 44 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert89
import hodge.MailletSplit

namespace MailletSplitP89
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 44).all (fun t => (FermatPrime.units 89).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 89) = true) (hb : Indecomp.bal 89 c = true) : Sym 89 c :=
  sym_of_all 44 c (MailletCert89.pairs c (inR_all 89 c hr) (bal_half 89 44 units_ok c hb))

/-- Every balanced list with entries in (0, 89) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 89) = true) (hb : Indecomp.bal 89 c = true) :
    PairsSplit.allPairs 89 (c.length + 1) c = true :=
  pairs_of_sym 89 (fun x => odd_ne x 44) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 89) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 89) = true)
    (hb : Indecomp.bal 89 c = true) : Split24.has24 89 c = true :=
  split24_of_sym 88 (fun x => odd_ne x 44) c h6 hr (sym c hr hb)

end MailletSplitP89

#print axioms MailletSplitP89.units_ok
#print axioms MailletSplitP89.all_pairs
#print axioms MailletSplitP89.split24

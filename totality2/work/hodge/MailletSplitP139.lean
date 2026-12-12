/-
  hodge/MailletSplitP139.lean — T41 (goals G529b, G526b at p = 139): balanced characters of degree 139 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert139 and hodge/MailletSplit; the units 1 ≤ t ≤ 69 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert139
import hodge.MailletSplit

namespace MailletSplitP139
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 69).all (fun t => (FermatPrime.units 139).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 139) = true) (hb : Indecomp.bal 139 c = true) : Sym 139 c :=
  sym_of_all 69 c (MailletCert139.pairs c (inR_all 139 c hr) (bal_half 139 69 units_ok c hb))

/-- Every balanced list with entries in (0, 139) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 139) = true) (hb : Indecomp.bal 139 c = true) :
    PairsSplit.allPairs 139 (c.length + 1) c = true :=
  pairs_of_sym 139 (fun x => odd_ne x 69) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 139) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 139) = true)
    (hb : Indecomp.bal 139 c = true) : Split24.has24 139 c = true :=
  split24_of_sym 138 (fun x => odd_ne x 69) c h6 hr (sym c hr hb)

end MailletSplitP139

#print axioms MailletSplitP139.units_ok
#print axioms MailletSplitP139.all_pairs
#print axioms MailletSplitP139.split24

/-
  hodge/MailletSplitP151.lean — T41 (goals G529b, G526b at p = 151): balanced characters of degree 151 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert151 and hodge/MailletSplit; the units 1 ≤ t ≤ 75 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert151
import hodge.MailletSplit

namespace MailletSplitP151
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 75).all (fun t => (FermatPrime.units 151).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 151) = true) (hb : Indecomp.bal 151 c = true) : Sym 151 c :=
  sym_of_all 75 c (MailletCert151.pairs c (inR_all 151 c hr) (bal_half 151 75 units_ok c hb))

/-- Every balanced list with entries in (0, 151) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 151) = true) (hb : Indecomp.bal 151 c = true) :
    PairsSplit.allPairs 151 (c.length + 1) c = true :=
  pairs_of_sym 151 (fun x => odd_ne x 75) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 151) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 151) = true)
    (hb : Indecomp.bal 151 c = true) : Split24.has24 151 c = true :=
  split24_of_sym 150 (fun x => odd_ne x 75) c h6 hr (sym c hr hb)

end MailletSplitP151

#print axioms MailletSplitP151.units_ok
#print axioms MailletSplitP151.all_pairs
#print axioms MailletSplitP151.split24

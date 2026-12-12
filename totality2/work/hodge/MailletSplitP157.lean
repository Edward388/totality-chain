/-
  hodge/MailletSplitP157.lean — T41 (goals G529b, G526b at p = 157): balanced characters of degree 157 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert157 and hodge/MailletSplit; the units 1 ≤ t ≤ 78 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert157
import hodge.MailletSplit

namespace MailletSplitP157
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 78).all (fun t => (FermatPrime.units 157).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 157) = true) (hb : Indecomp.bal 157 c = true) : Sym 157 c :=
  sym_of_all 78 c (MailletCert157.pairs c (inR_all 157 c hr) (bal_half 157 78 units_ok c hb))

/-- Every balanced list with entries in (0, 157) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 157) = true) (hb : Indecomp.bal 157 c = true) :
    PairsSplit.allPairs 157 (c.length + 1) c = true :=
  pairs_of_sym 157 (fun x => odd_ne x 78) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 157) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 157) = true)
    (hb : Indecomp.bal 157 c = true) : Split24.has24 157 c = true :=
  split24_of_sym 156 (fun x => odd_ne x 78) c h6 hr (sym c hr hb)

end MailletSplitP157

#print axioms MailletSplitP157.units_ok
#print axioms MailletSplitP157.all_pairs
#print axioms MailletSplitP157.split24

/-
  hodge/MailletSplitP211.lean — T41 (goals G529b, G526b at p = 211): balanced characters of degree 211 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert211 and hodge/MailletSplit; the units 1 ≤ t ≤ 105 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert211
import hodge.MailletSplit

namespace MailletSplitP211
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 105).all (fun t => (FermatPrime.units 211).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 211) = true) (hb : Indecomp.bal 211 c = true) : Sym 211 c :=
  sym_of_all 105 c (MailletCert211.pairs c (inR_all 211 c hr) (bal_half 211 105 units_ok c hb))

/-- Every balanced list with entries in (0, 211) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 211) = true) (hb : Indecomp.bal 211 c = true) :
    PairsSplit.allPairs 211 (c.length + 1) c = true :=
  pairs_of_sym 211 (fun x => odd_ne x 105) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 211) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 211) = true)
    (hb : Indecomp.bal 211 c = true) : Split24.has24 211 c = true :=
  split24_of_sym 210 (fun x => odd_ne x 105) c h6 hr (sym c hr hb)

end MailletSplitP211

#print axioms MailletSplitP211.units_ok
#print axioms MailletSplitP211.all_pairs
#print axioms MailletSplitP211.split24

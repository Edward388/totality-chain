/-
  hodge/MailletSplitP167.lean — T41 (goals G529b, G526b at p = 167): balanced characters of degree 167 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert167 and hodge/MailletSplit; the units 1 ≤ t ≤ 83 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert167
import hodge.MailletSplit

namespace MailletSplitP167
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 83).all (fun t => (FermatPrime.units 167).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 167) = true) (hb : Indecomp.bal 167 c = true) : Sym 167 c :=
  sym_of_all 83 c (MailletCert167.pairs c (inR_all 167 c hr) (bal_half 167 83 units_ok c hb))

/-- Every balanced list with entries in (0, 167) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 167) = true) (hb : Indecomp.bal 167 c = true) :
    PairsSplit.allPairs 167 (c.length + 1) c = true :=
  pairs_of_sym 167 (fun x => odd_ne x 83) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 167) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 167) = true)
    (hb : Indecomp.bal 167 c = true) : Split24.has24 167 c = true :=
  split24_of_sym 166 (fun x => odd_ne x 83) c h6 hr (sym c hr hb)

end MailletSplitP167

#print axioms MailletSplitP167.units_ok
#print axioms MailletSplitP167.all_pairs
#print axioms MailletSplitP167.split24

/-
  hodge/MailletSplitP197.lean — T41 (goals G529b, G526b at p = 197): balanced characters of degree 197 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert197 and hodge/MailletSplit; the units 1 ≤ t ≤ 98 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert197
import hodge.MailletSplit

namespace MailletSplitP197
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 98).all (fun t => (FermatPrime.units 197).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 197) = true) (hb : Indecomp.bal 197 c = true) : Sym 197 c :=
  sym_of_all 98 c (MailletCert197.pairs c (inR_all 197 c hr) (bal_half 197 98 units_ok c hb))

/-- Every balanced list with entries in (0, 197) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 197) = true) (hb : Indecomp.bal 197 c = true) :
    PairsSplit.allPairs 197 (c.length + 1) c = true :=
  pairs_of_sym 197 (fun x => odd_ne x 98) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 197) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 197) = true)
    (hb : Indecomp.bal 197 c = true) : Split24.has24 197 c = true :=
  split24_of_sym 196 (fun x => odd_ne x 98) c h6 hr (sym c hr hb)

end MailletSplitP197

#print axioms MailletSplitP197.units_ok
#print axioms MailletSplitP197.all_pairs
#print axioms MailletSplitP197.split24

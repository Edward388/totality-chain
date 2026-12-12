/-
  hodge/MailletSplitP227.lean — T41 (goals G529b, G526b at p = 227): balanced characters of degree 227 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert227 and hodge/MailletSplit; the units 1 ≤ t ≤ 113 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert227
import hodge.MailletSplit

namespace MailletSplitP227
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 113).all (fun t => (FermatPrime.units 227).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 227) = true) (hb : Indecomp.bal 227 c = true) : Sym 227 c :=
  sym_of_all 113 c (MailletCert227.pairs c (inR_all 227 c hr) (bal_half 227 113 units_ok c hb))

/-- Every balanced list with entries in (0, 227) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 227) = true) (hb : Indecomp.bal 227 c = true) :
    PairsSplit.allPairs 227 (c.length + 1) c = true :=
  pairs_of_sym 227 (fun x => odd_ne x 113) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 227) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 227) = true)
    (hb : Indecomp.bal 227 c = true) : Split24.has24 227 c = true :=
  split24_of_sym 226 (fun x => odd_ne x 113) c h6 hr (sym c hr hb)

end MailletSplitP227

#print axioms MailletSplitP227.units_ok
#print axioms MailletSplitP227.all_pairs
#print axioms MailletSplitP227.split24

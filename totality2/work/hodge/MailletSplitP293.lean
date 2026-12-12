/-
  hodge/MailletSplitP293.lean — T41 (goals G529b, G526b at p = 293): balanced characters of degree 293 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert293 and hodge/MailletSplit; the units 1 ≤ t ≤ 146 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert293
import hodge.MailletSplit

namespace MailletSplitP293
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 146).all (fun t => (FermatPrime.units 293).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 293) = true) (hb : Indecomp.bal 293 c = true) : Sym 293 c :=
  sym_of_all 146 c (MailletCert293.pairs c (inR_all 293 c hr) (bal_half 293 146 units_ok c hb))

/-- Every balanced list with entries in (0, 293) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 293) = true) (hb : Indecomp.bal 293 c = true) :
    PairsSplit.allPairs 293 (c.length + 1) c = true :=
  pairs_of_sym 293 (fun x => odd_ne x 146) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 293) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 293) = true)
    (hb : Indecomp.bal 293 c = true) : Split24.has24 293 c = true :=
  split24_of_sym 292 (fun x => odd_ne x 146) c h6 hr (sym c hr hb)

end MailletSplitP293

#print axioms MailletSplitP293.units_ok
#print axioms MailletSplitP293.all_pairs
#print axioms MailletSplitP293.split24

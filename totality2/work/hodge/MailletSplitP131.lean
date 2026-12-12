/-
  hodge/MailletSplitP131.lean — T41 (goals G529b, G526b at p = 131): balanced characters of degree 131 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert131 and hodge/MailletSplit; the units 1 ≤ t ≤ 65 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert131
import hodge.MailletSplit

namespace MailletSplitP131
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 65).all (fun t => (FermatPrime.units 131).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 131) = true) (hb : Indecomp.bal 131 c = true) : Sym 131 c :=
  sym_of_all 65 c (MailletCert131.pairs c (inR_all 131 c hr) (bal_half 131 65 units_ok c hb))

/-- Every balanced list with entries in (0, 131) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 131) = true) (hb : Indecomp.bal 131 c = true) :
    PairsSplit.allPairs 131 (c.length + 1) c = true :=
  pairs_of_sym 131 (fun x => odd_ne x 65) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 131) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 131) = true)
    (hb : Indecomp.bal 131 c = true) : Split24.has24 131 c = true :=
  split24_of_sym 130 (fun x => odd_ne x 65) c h6 hr (sym c hr hb)

end MailletSplitP131

#print axioms MailletSplitP131.units_ok
#print axioms MailletSplitP131.all_pairs
#print axioms MailletSplitP131.split24

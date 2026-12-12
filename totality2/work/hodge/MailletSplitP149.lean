/-
  hodge/MailletSplitP149.lean — T41 (goals G529b, G526b at p = 149): balanced characters of degree 149 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert149 and hodge/MailletSplit; the units 1 ≤ t ≤ 74 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert149
import hodge.MailletSplit

namespace MailletSplitP149
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 74).all (fun t => (FermatPrime.units 149).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 149) = true) (hb : Indecomp.bal 149 c = true) : Sym 149 c :=
  sym_of_all 74 c (MailletCert149.pairs c (inR_all 149 c hr) (bal_half 149 74 units_ok c hb))

/-- Every balanced list with entries in (0, 149) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 149) = true) (hb : Indecomp.bal 149 c = true) :
    PairsSplit.allPairs 149 (c.length + 1) c = true :=
  pairs_of_sym 149 (fun x => odd_ne x 74) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 149) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 149) = true)
    (hb : Indecomp.bal 149 c = true) : Split24.has24 149 c = true :=
  split24_of_sym 148 (fun x => odd_ne x 74) c h6 hr (sym c hr hb)

end MailletSplitP149

#print axioms MailletSplitP149.units_ok
#print axioms MailletSplitP149.all_pairs
#print axioms MailletSplitP149.split24

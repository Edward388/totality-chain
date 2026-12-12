/-
  hodge/MailletSplitP61.lean — T41 (goals G529b, G526b at p = 61): balanced characters of degree 61 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert61 and hodge/MailletSplit; the units 1 ≤ t ≤ 30 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert61
import hodge.MailletSplit

namespace MailletSplitP61
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 30).all (fun t => (FermatPrime.units 61).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 61) = true) (hb : Indecomp.bal 61 c = true) : Sym 61 c :=
  sym_of_all 30 c (MailletCert61.pairs c (inR_all 61 c hr) (bal_half 61 30 units_ok c hb))

/-- Every balanced list with entries in (0, 61) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 61) = true) (hb : Indecomp.bal 61 c = true) :
    PairsSplit.allPairs 61 (c.length + 1) c = true :=
  pairs_of_sym 61 (fun x => odd_ne x 30) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 61) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 61) = true)
    (hb : Indecomp.bal 61 c = true) : Split24.has24 61 c = true :=
  split24_of_sym 60 (fun x => odd_ne x 30) c h6 hr (sym c hr hb)

end MailletSplitP61

#print axioms MailletSplitP61.units_ok
#print axioms MailletSplitP61.all_pairs
#print axioms MailletSplitP61.split24

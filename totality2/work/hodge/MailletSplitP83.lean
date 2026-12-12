/-
  hodge/MailletSplitP83.lean — T41 (goals G529b, G526b at p = 83): balanced characters of degree 83 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert83 and hodge/MailletSplit; the units 1 ≤ t ≤ 41 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert83
import hodge.MailletSplit

namespace MailletSplitP83
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 41).all (fun t => (FermatPrime.units 83).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 83) = true) (hb : Indecomp.bal 83 c = true) : Sym 83 c :=
  sym_of_all 41 c (MailletCert83.pairs c (inR_all 83 c hr) (bal_half 83 41 units_ok c hb))

/-- Every balanced list with entries in (0, 83) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 83) = true) (hb : Indecomp.bal 83 c = true) :
    PairsSplit.allPairs 83 (c.length + 1) c = true :=
  pairs_of_sym 83 (fun x => odd_ne x 41) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 83) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 83) = true)
    (hb : Indecomp.bal 83 c = true) : Split24.has24 83 c = true :=
  split24_of_sym 82 (fun x => odd_ne x 41) c h6 hr (sym c hr hb)

end MailletSplitP83

#print axioms MailletSplitP83.units_ok
#print axioms MailletSplitP83.all_pairs
#print axioms MailletSplitP83.split24

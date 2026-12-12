/-
  hodge/MailletSplitP107.lean — T41 (goals G529b, G526b at p = 107): balanced characters of degree 107 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert107 and hodge/MailletSplit; the units 1 ≤ t ≤ 53 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert107
import hodge.MailletSplit

namespace MailletSplitP107
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 53).all (fun t => (FermatPrime.units 107).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 107) = true) (hb : Indecomp.bal 107 c = true) : Sym 107 c :=
  sym_of_all 53 c (MailletCert107.pairs c (inR_all 107 c hr) (bal_half 107 53 units_ok c hb))

/-- Every balanced list with entries in (0, 107) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 107) = true) (hb : Indecomp.bal 107 c = true) :
    PairsSplit.allPairs 107 (c.length + 1) c = true :=
  pairs_of_sym 107 (fun x => odd_ne x 53) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 107) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 107) = true)
    (hb : Indecomp.bal 107 c = true) : Split24.has24 107 c = true :=
  split24_of_sym 106 (fun x => odd_ne x 53) c h6 hr (sym c hr hb)

end MailletSplitP107

#print axioms MailletSplitP107.units_ok
#print axioms MailletSplitP107.all_pairs
#print axioms MailletSplitP107.split24

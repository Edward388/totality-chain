/-
  hodge/MailletSplitP31.lean — T41 (goals G529b, G526b at p = 31): balanced characters of degree 31 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert31 and hodge/MailletSplit; the units 1 ≤ t ≤ 15 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert31
import hodge.MailletSplit

namespace MailletSplitP31
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 15).all (fun t => (FermatPrime.units 31).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 31) = true) (hb : Indecomp.bal 31 c = true) : Sym 31 c :=
  sym_of_all 15 c (MailletCert31.pairs c (inR_all 31 c hr) (bal_half 31 15 units_ok c hb))

/-- Every balanced list with entries in (0, 31) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 31) = true) (hb : Indecomp.bal 31 c = true) :
    PairsSplit.allPairs 31 (c.length + 1) c = true :=
  pairs_of_sym 31 (fun x => odd_ne x 15) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 31) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 31) = true)
    (hb : Indecomp.bal 31 c = true) : Split24.has24 31 c = true :=
  split24_of_sym 30 (fun x => odd_ne x 15) c h6 hr (sym c hr hb)

end MailletSplitP31

#print axioms MailletSplitP31.units_ok
#print axioms MailletSplitP31.all_pairs
#print axioms MailletSplitP31.split24

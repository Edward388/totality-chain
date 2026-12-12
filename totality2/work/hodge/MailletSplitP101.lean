/-
  hodge/MailletSplitP101.lean — T41 (goals G529b, G526b at p = 101): balanced characters of degree 101 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert101 and hodge/MailletSplit; the units 1 ≤ t ≤ 50 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert101
import hodge.MailletSplit

namespace MailletSplitP101
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 50).all (fun t => (FermatPrime.units 101).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 101) = true) (hb : Indecomp.bal 101 c = true) : Sym 101 c :=
  sym_of_all 50 c (MailletCert101.pairs c (inR_all 101 c hr) (bal_half 101 50 units_ok c hb))

/-- Every balanced list with entries in (0, 101) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 101) = true) (hb : Indecomp.bal 101 c = true) :
    PairsSplit.allPairs 101 (c.length + 1) c = true :=
  pairs_of_sym 101 (fun x => odd_ne x 50) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 101) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 101) = true)
    (hb : Indecomp.bal 101 c = true) : Split24.has24 101 c = true :=
  split24_of_sym 100 (fun x => odd_ne x 50) c h6 hr (sym c hr hb)

end MailletSplitP101

#print axioms MailletSplitP101.units_ok
#print axioms MailletSplitP101.all_pairs
#print axioms MailletSplitP101.split24

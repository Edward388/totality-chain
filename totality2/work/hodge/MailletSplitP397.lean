/-
  hodge/MailletSplitP397.lean — T41 (goals G529b, G526b at p = 397): balanced characters of degree 397 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert397 and hodge/MailletSplit; the units 1 ≤ t ≤ 198 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert397
import hodge.MailletSplit

namespace MailletSplitP397
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 198).all (fun t => (FermatPrime.units 397).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 397) = true) (hb : Indecomp.bal 397 c = true) : Sym 397 c :=
  sym_of_all 198 c (MailletCert397.pairs c (inR_all 397 c hr) (bal_half 397 198 units_ok c hb))

/-- Every balanced list with entries in (0, 397) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 397) = true) (hb : Indecomp.bal 397 c = true) :
    PairsSplit.allPairs 397 (c.length + 1) c = true :=
  pairs_of_sym 397 (fun x => odd_ne x 198) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 397) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 397) = true)
    (hb : Indecomp.bal 397 c = true) : Split24.has24 397 c = true :=
  split24_of_sym 396 (fun x => odd_ne x 198) c h6 hr (sym c hr hb)

end MailletSplitP397

#print axioms MailletSplitP397.units_ok
#print axioms MailletSplitP397.all_pairs
#print axioms MailletSplitP397.split24

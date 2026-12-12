/-
  hodge/MailletSplitP349.lean — T41 (goals G529b, G526b at p = 349): balanced characters of degree 349 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert349 and hodge/MailletSplit; the units 1 ≤ t ≤ 174 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert349
import hodge.MailletSplit

namespace MailletSplitP349
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 174).all (fun t => (FermatPrime.units 349).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 349) = true) (hb : Indecomp.bal 349 c = true) : Sym 349 c :=
  sym_of_all 174 c (MailletCert349.pairs c (inR_all 349 c hr) (bal_half 349 174 units_ok c hb))

/-- Every balanced list with entries in (0, 349) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 349) = true) (hb : Indecomp.bal 349 c = true) :
    PairsSplit.allPairs 349 (c.length + 1) c = true :=
  pairs_of_sym 349 (fun x => odd_ne x 174) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 349) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 349) = true)
    (hb : Indecomp.bal 349 c = true) : Split24.has24 349 c = true :=
  split24_of_sym 348 (fun x => odd_ne x 174) c h6 hr (sym c hr hb)

end MailletSplitP349

#print axioms MailletSplitP349.units_ok
#print axioms MailletSplitP349.all_pairs
#print axioms MailletSplitP349.split24

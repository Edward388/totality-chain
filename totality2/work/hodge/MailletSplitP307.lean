/-
  hodge/MailletSplitP307.lean — T41 (goals G529b, G526b at p = 307): balanced characters of degree 307 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert307 and hodge/MailletSplit; the units 1 ≤ t ≤ 153 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert307
import hodge.MailletSplit

namespace MailletSplitP307
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 153).all (fun t => (FermatPrime.units 307).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 307) = true) (hb : Indecomp.bal 307 c = true) : Sym 307 c :=
  sym_of_all 153 c (MailletCert307.pairs c (inR_all 307 c hr) (bal_half 307 153 units_ok c hb))

/-- Every balanced list with entries in (0, 307) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 307) = true) (hb : Indecomp.bal 307 c = true) :
    PairsSplit.allPairs 307 (c.length + 1) c = true :=
  pairs_of_sym 307 (fun x => odd_ne x 153) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 307) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 307) = true)
    (hb : Indecomp.bal 307 c = true) : Split24.has24 307 c = true :=
  split24_of_sym 306 (fun x => odd_ne x 153) c h6 hr (sym c hr hb)

end MailletSplitP307

#print axioms MailletSplitP307.units_ok
#print axioms MailletSplitP307.all_pairs
#print axioms MailletSplitP307.split24

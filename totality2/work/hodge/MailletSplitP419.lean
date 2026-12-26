/-
  hodge/MailletSplitP419.lean — T41 (goals G529b, G526b at p = 419): balanced characters of degree 419 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert419 and hodge/MailletSplit; the units 1 ≤ t ≤ 209 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert419
import hodge.MailletSplit

namespace MailletSplitP419
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 209).all (fun t => (FermatPrime.units 419).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 419) = true) (hb : Indecomp.bal 419 c = true) : Sym 419 c :=
  sym_of_all 209 c (MailletCert419.pairs c (inR_all 419 c hr) (bal_half 419 209 units_ok c hb))

/-- Every balanced list with entries in (0, 419) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 419) = true) (hb : Indecomp.bal 419 c = true) :
    PairsSplit.allPairs 419 (c.length + 1) c = true :=
  pairs_of_sym 419 (fun x => odd_ne x 209) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 419) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 419) = true)
    (hb : Indecomp.bal 419 c = true) : Split24.has24 419 c = true :=
  split24_of_sym 418 (fun x => odd_ne x 209) c h6 hr (sym c hr hb)

end MailletSplitP419

#print axioms MailletSplitP419.units_ok
#print axioms MailletSplitP419.all_pairs
#print axioms MailletSplitP419.split24

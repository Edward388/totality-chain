/-
  hodge/MailletSplitP317.lean — T41 (goals G529b, G526b at p = 317): balanced characters of degree 317 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert317 and hodge/MailletSplit; the units 1 ≤ t ≤ 158 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert317
import hodge.MailletSplit

namespace MailletSplitP317
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 158).all (fun t => (FermatPrime.units 317).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 317) = true) (hb : Indecomp.bal 317 c = true) : Sym 317 c :=
  sym_of_all 158 c (MailletCert317.pairs c (inR_all 317 c hr) (bal_half 317 158 units_ok c hb))

/-- Every balanced list with entries in (0, 317) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 317) = true) (hb : Indecomp.bal 317 c = true) :
    PairsSplit.allPairs 317 (c.length + 1) c = true :=
  pairs_of_sym 317 (fun x => odd_ne x 158) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 317) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 317) = true)
    (hb : Indecomp.bal 317 c = true) : Split24.has24 317 c = true :=
  split24_of_sym 316 (fun x => odd_ne x 158) c h6 hr (sym c hr hb)

end MailletSplitP317

#print axioms MailletSplitP317.units_ok
#print axioms MailletSplitP317.all_pairs
#print axioms MailletSplitP317.split24

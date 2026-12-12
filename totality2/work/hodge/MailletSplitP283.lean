/-
  hodge/MailletSplitP283.lean — T41 (goals G529b, G526b at p = 283): balanced characters of degree 283 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert283 and hodge/MailletSplit; the units 1 ≤ t ≤ 141 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert283
import hodge.MailletSplit

namespace MailletSplitP283
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 141).all (fun t => (FermatPrime.units 283).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 283) = true) (hb : Indecomp.bal 283 c = true) : Sym 283 c :=
  sym_of_all 141 c (MailletCert283.pairs c (inR_all 283 c hr) (bal_half 283 141 units_ok c hb))

/-- Every balanced list with entries in (0, 283) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 283) = true) (hb : Indecomp.bal 283 c = true) :
    PairsSplit.allPairs 283 (c.length + 1) c = true :=
  pairs_of_sym 283 (fun x => odd_ne x 141) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 283) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 283) = true)
    (hb : Indecomp.bal 283 c = true) : Split24.has24 283 c = true :=
  split24_of_sym 282 (fun x => odd_ne x 141) c h6 hr (sym c hr hb)

end MailletSplitP283

#print axioms MailletSplitP283.units_ok
#print axioms MailletSplitP283.all_pairs
#print axioms MailletSplitP283.split24

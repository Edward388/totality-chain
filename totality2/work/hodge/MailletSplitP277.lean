/-
  hodge/MailletSplitP277.lean — T41 (goals G529b, G526b at p = 277): balanced characters of degree 277 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert277 and hodge/MailletSplit; the units 1 ≤ t ≤ 138 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert277
import hodge.MailletSplit

namespace MailletSplitP277
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 138).all (fun t => (FermatPrime.units 277).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 277) = true) (hb : Indecomp.bal 277 c = true) : Sym 277 c :=
  sym_of_all 138 c (MailletCert277.pairs c (inR_all 277 c hr) (bal_half 277 138 units_ok c hb))

/-- Every balanced list with entries in (0, 277) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 277) = true) (hb : Indecomp.bal 277 c = true) :
    PairsSplit.allPairs 277 (c.length + 1) c = true :=
  pairs_of_sym 277 (fun x => odd_ne x 138) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 277) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 277) = true)
    (hb : Indecomp.bal 277 c = true) : Split24.has24 277 c = true :=
  split24_of_sym 276 (fun x => odd_ne x 138) c h6 hr (sym c hr hb)

end MailletSplitP277

#print axioms MailletSplitP277.units_ok
#print axioms MailletSplitP277.all_pairs
#print axioms MailletSplitP277.split24

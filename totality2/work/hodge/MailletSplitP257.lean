/-
  hodge/MailletSplitP257.lean — T41 (goals G529b, G526b at p = 257): balanced characters of degree 257 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert257 and hodge/MailletSplit; the units 1 ≤ t ≤ 128 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert257
import hodge.MailletSplit

namespace MailletSplitP257
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 128).all (fun t => (FermatPrime.units 257).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 257) = true) (hb : Indecomp.bal 257 c = true) : Sym 257 c :=
  sym_of_all 128 c (MailletCert257.pairs c (inR_all 257 c hr) (bal_half 257 128 units_ok c hb))

/-- Every balanced list with entries in (0, 257) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 257) = true) (hb : Indecomp.bal 257 c = true) :
    PairsSplit.allPairs 257 (c.length + 1) c = true :=
  pairs_of_sym 257 (fun x => odd_ne x 128) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 257) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 257) = true)
    (hb : Indecomp.bal 257 c = true) : Split24.has24 257 c = true :=
  split24_of_sym 256 (fun x => odd_ne x 128) c h6 hr (sym c hr hb)

end MailletSplitP257

#print axioms MailletSplitP257.units_ok
#print axioms MailletSplitP257.all_pairs
#print axioms MailletSplitP257.split24

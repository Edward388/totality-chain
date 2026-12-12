/-
  hodge/MailletSplitP127.lean — T41 (goals G529b, G526b at p = 127): balanced characters of degree 127 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert127 and hodge/MailletSplit; the units 1 ≤ t ≤ 63 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert127
import hodge.MailletSplit

namespace MailletSplitP127
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 63).all (fun t => (FermatPrime.units 127).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 127) = true) (hb : Indecomp.bal 127 c = true) : Sym 127 c :=
  sym_of_all 63 c (MailletCert127.pairs c (inR_all 127 c hr) (bal_half 127 63 units_ok c hb))

/-- Every balanced list with entries in (0, 127) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 127) = true) (hb : Indecomp.bal 127 c = true) :
    PairsSplit.allPairs 127 (c.length + 1) c = true :=
  pairs_of_sym 127 (fun x => odd_ne x 63) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 127) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 127) = true)
    (hb : Indecomp.bal 127 c = true) : Split24.has24 127 c = true :=
  split24_of_sym 126 (fun x => odd_ne x 63) c h6 hr (sym c hr hb)

end MailletSplitP127

#print axioms MailletSplitP127.units_ok
#print axioms MailletSplitP127.all_pairs
#print axioms MailletSplitP127.split24

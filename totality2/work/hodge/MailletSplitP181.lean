/-
  hodge/MailletSplitP181.lean — T41 (goals G529b, G526b at p = 181): balanced characters of degree 181 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert181 and hodge/MailletSplit; the units 1 ≤ t ≤ 90 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert181
import hodge.MailletSplit

namespace MailletSplitP181
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 90).all (fun t => (FermatPrime.units 181).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 181) = true) (hb : Indecomp.bal 181 c = true) : Sym 181 c :=
  sym_of_all 90 c (MailletCert181.pairs c (inR_all 181 c hr) (bal_half 181 90 units_ok c hb))

/-- Every balanced list with entries in (0, 181) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 181) = true) (hb : Indecomp.bal 181 c = true) :
    PairsSplit.allPairs 181 (c.length + 1) c = true :=
  pairs_of_sym 181 (fun x => odd_ne x 90) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 181) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 181) = true)
    (hb : Indecomp.bal 181 c = true) : Split24.has24 181 c = true :=
  split24_of_sym 180 (fun x => odd_ne x 90) c h6 hr (sym c hr hb)

end MailletSplitP181

#print axioms MailletSplitP181.units_ok
#print axioms MailletSplitP181.all_pairs
#print axioms MailletSplitP181.split24

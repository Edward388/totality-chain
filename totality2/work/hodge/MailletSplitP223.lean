/-
  hodge/MailletSplitP223.lean — T41 (goals G529b, G526b at p = 223): balanced characters of degree 223 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert223 and hodge/MailletSplit; the units 1 ≤ t ≤ 111 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert223
import hodge.MailletSplit

namespace MailletSplitP223
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 111).all (fun t => (FermatPrime.units 223).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 223) = true) (hb : Indecomp.bal 223 c = true) : Sym 223 c :=
  sym_of_all 111 c (MailletCert223.pairs c (inR_all 223 c hr) (bal_half 223 111 units_ok c hb))

/-- Every balanced list with entries in (0, 223) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 223) = true) (hb : Indecomp.bal 223 c = true) :
    PairsSplit.allPairs 223 (c.length + 1) c = true :=
  pairs_of_sym 223 (fun x => odd_ne x 111) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 223) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 223) = true)
    (hb : Indecomp.bal 223 c = true) : Split24.has24 223 c = true :=
  split24_of_sym 222 (fun x => odd_ne x 111) c h6 hr (sym c hr hb)

end MailletSplitP223

#print axioms MailletSplitP223.units_ok
#print axioms MailletSplitP223.all_pairs
#print axioms MailletSplitP223.split24

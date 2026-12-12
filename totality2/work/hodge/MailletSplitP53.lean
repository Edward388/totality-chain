/-
  hodge/MailletSplitP53.lean — T41 (goals G529b, G526b at p = 53): balanced characters of degree 53 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert53 and hodge/MailletSplit; the units 1 ≤ t ≤ 26 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert53
import hodge.MailletSplit

namespace MailletSplitP53
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 26).all (fun t => (FermatPrime.units 53).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 53) = true) (hb : Indecomp.bal 53 c = true) : Sym 53 c :=
  sym_of_all 26 c (MailletCert53.pairs c (inR_all 53 c hr) (bal_half 53 26 units_ok c hb))

/-- Every balanced list with entries in (0, 53) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 53) = true) (hb : Indecomp.bal 53 c = true) :
    PairsSplit.allPairs 53 (c.length + 1) c = true :=
  pairs_of_sym 53 (fun x => odd_ne x 26) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 53) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 53) = true)
    (hb : Indecomp.bal 53 c = true) : Split24.has24 53 c = true :=
  split24_of_sym 52 (fun x => odd_ne x 26) c h6 hr (sym c hr hb)

end MailletSplitP53

#print axioms MailletSplitP53.units_ok
#print axioms MailletSplitP53.all_pairs
#print axioms MailletSplitP53.split24

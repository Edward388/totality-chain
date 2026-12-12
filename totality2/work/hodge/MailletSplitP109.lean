/-
  hodge/MailletSplitP109.lean — T41 (goals G529b, G526b at p = 109): balanced characters of degree 109 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert109 and hodge/MailletSplit; the units 1 ≤ t ≤ 54 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert109
import hodge.MailletSplit

namespace MailletSplitP109
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 54).all (fun t => (FermatPrime.units 109).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 109) = true) (hb : Indecomp.bal 109 c = true) : Sym 109 c :=
  sym_of_all 54 c (MailletCert109.pairs c (inR_all 109 c hr) (bal_half 109 54 units_ok c hb))

/-- Every balanced list with entries in (0, 109) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 109) = true) (hb : Indecomp.bal 109 c = true) :
    PairsSplit.allPairs 109 (c.length + 1) c = true :=
  pairs_of_sym 109 (fun x => odd_ne x 54) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 109) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 109) = true)
    (hb : Indecomp.bal 109 c = true) : Split24.has24 109 c = true :=
  split24_of_sym 108 (fun x => odd_ne x 54) c h6 hr (sym c hr hb)

end MailletSplitP109

#print axioms MailletSplitP109.units_ok
#print axioms MailletSplitP109.all_pairs
#print axioms MailletSplitP109.split24

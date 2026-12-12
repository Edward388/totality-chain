/-
  hodge/MailletSplitP71.lean — T41 (goals G529b, G526b at p = 71): balanced characters of degree 71 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert71 and hodge/MailletSplit; the units 1 ≤ t ≤ 35 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert71
import hodge.MailletSplit

namespace MailletSplitP71
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 35).all (fun t => (FermatPrime.units 71).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 71) = true) (hb : Indecomp.bal 71 c = true) : Sym 71 c :=
  sym_of_all 35 c (MailletCert71.pairs c (inR_all 71 c hr) (bal_half 71 35 units_ok c hb))

/-- Every balanced list with entries in (0, 71) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 71) = true) (hb : Indecomp.bal 71 c = true) :
    PairsSplit.allPairs 71 (c.length + 1) c = true :=
  pairs_of_sym 71 (fun x => odd_ne x 35) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 71) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 71) = true)
    (hb : Indecomp.bal 71 c = true) : Split24.has24 71 c = true :=
  split24_of_sym 70 (fun x => odd_ne x 35) c h6 hr (sym c hr hb)

end MailletSplitP71

#print axioms MailletSplitP71.units_ok
#print axioms MailletSplitP71.all_pairs
#print axioms MailletSplitP71.split24

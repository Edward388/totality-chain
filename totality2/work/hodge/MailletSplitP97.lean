/-
  hodge/MailletSplitP97.lean — T41 (goals G529b, G526b at p = 97): balanced characters of degree 97 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert97 and hodge/MailletSplit; the units 1 ≤ t ≤ 48 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert97
import hodge.MailletSplit

namespace MailletSplitP97
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 48).all (fun t => (FermatPrime.units 97).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 97) = true) (hb : Indecomp.bal 97 c = true) : Sym 97 c :=
  sym_of_all 48 c (MailletCert97.pairs c (inR_all 97 c hr) (bal_half 97 48 units_ok c hb))

/-- Every balanced list with entries in (0, 97) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 97) = true) (hb : Indecomp.bal 97 c = true) :
    PairsSplit.allPairs 97 (c.length + 1) c = true :=
  pairs_of_sym 97 (fun x => odd_ne x 48) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 97) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 97) = true)
    (hb : Indecomp.bal 97 c = true) : Split24.has24 97 c = true :=
  split24_of_sym 96 (fun x => odd_ne x 48) c h6 hr (sym c hr hb)

end MailletSplitP97

#print axioms MailletSplitP97.units_ok
#print axioms MailletSplitP97.all_pairs
#print axioms MailletSplitP97.split24

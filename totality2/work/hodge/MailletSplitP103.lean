/-
  hodge/MailletSplitP103.lean — T41 (goals G529b, G526b at p = 103): balanced characters of degree 103 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert103 and hodge/MailletSplit; the units 1 ≤ t ≤ 51 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert103
import hodge.MailletSplit

namespace MailletSplitP103
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 51).all (fun t => (FermatPrime.units 103).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 103) = true) (hb : Indecomp.bal 103 c = true) : Sym 103 c :=
  sym_of_all 51 c (MailletCert103.pairs c (inR_all 103 c hr) (bal_half 103 51 units_ok c hb))

/-- Every balanced list with entries in (0, 103) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 103) = true) (hb : Indecomp.bal 103 c = true) :
    PairsSplit.allPairs 103 (c.length + 1) c = true :=
  pairs_of_sym 103 (fun x => odd_ne x 51) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 103) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 103) = true)
    (hb : Indecomp.bal 103 c = true) : Split24.has24 103 c = true :=
  split24_of_sym 102 (fun x => odd_ne x 51) c h6 hr (sym c hr hb)

end MailletSplitP103

#print axioms MailletSplitP103.units_ok
#print axioms MailletSplitP103.all_pairs
#print axioms MailletSplitP103.split24

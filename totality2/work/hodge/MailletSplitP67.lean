/-
  hodge/MailletSplitP67.lean — T41 (goals G529b, G526b at p = 67): balanced characters of degree 67 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert67 and hodge/MailletSplit; the units 1 ≤ t ≤ 33 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert67
import hodge.MailletSplit

namespace MailletSplitP67
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 33).all (fun t => (FermatPrime.units 67).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 67) = true) (hb : Indecomp.bal 67 c = true) : Sym 67 c :=
  sym_of_all 33 c (MailletCert67.pairs c (inR_all 67 c hr) (bal_half 67 33 units_ok c hb))

/-- Every balanced list with entries in (0, 67) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 67) = true) (hb : Indecomp.bal 67 c = true) :
    PairsSplit.allPairs 67 (c.length + 1) c = true :=
  pairs_of_sym 67 (fun x => odd_ne x 33) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 67) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 67) = true)
    (hb : Indecomp.bal 67 c = true) : Split24.has24 67 c = true :=
  split24_of_sym 66 (fun x => odd_ne x 33) c h6 hr (sym c hr hb)

end MailletSplitP67

#print axioms MailletSplitP67.units_ok
#print axioms MailletSplitP67.all_pairs
#print axioms MailletSplitP67.split24

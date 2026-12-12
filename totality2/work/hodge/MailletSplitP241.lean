/-
  hodge/MailletSplitP241.lean — T41 (goals G529b, G526b at p = 241): balanced characters of degree 241 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert241 and hodge/MailletSplit; the units 1 ≤ t ≤ 120 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert241
import hodge.MailletSplit

namespace MailletSplitP241
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 120).all (fun t => (FermatPrime.units 241).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 241) = true) (hb : Indecomp.bal 241 c = true) : Sym 241 c :=
  sym_of_all 120 c (MailletCert241.pairs c (inR_all 241 c hr) (bal_half 241 120 units_ok c hb))

/-- Every balanced list with entries in (0, 241) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 241) = true) (hb : Indecomp.bal 241 c = true) :
    PairsSplit.allPairs 241 (c.length + 1) c = true :=
  pairs_of_sym 241 (fun x => odd_ne x 120) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 241) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 241) = true)
    (hb : Indecomp.bal 241 c = true) : Split24.has24 241 c = true :=
  split24_of_sym 240 (fun x => odd_ne x 120) c h6 hr (sym c hr hb)

end MailletSplitP241

#print axioms MailletSplitP241.units_ok
#print axioms MailletSplitP241.all_pairs
#print axioms MailletSplitP241.split24

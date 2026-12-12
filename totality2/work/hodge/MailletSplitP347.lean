/-
  hodge/MailletSplitP347.lean — T41 (goals G529b, G526b at p = 347): balanced characters of degree 347 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert347 and hodge/MailletSplit; the units 1 ≤ t ≤ 173 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert347
import hodge.MailletSplit

namespace MailletSplitP347
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 173).all (fun t => (FermatPrime.units 347).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 347) = true) (hb : Indecomp.bal 347 c = true) : Sym 347 c :=
  sym_of_all 173 c (MailletCert347.pairs c (inR_all 347 c hr) (bal_half 347 173 units_ok c hb))

/-- Every balanced list with entries in (0, 347) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 347) = true) (hb : Indecomp.bal 347 c = true) :
    PairsSplit.allPairs 347 (c.length + 1) c = true :=
  pairs_of_sym 347 (fun x => odd_ne x 173) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 347) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 347) = true)
    (hb : Indecomp.bal 347 c = true) : Split24.has24 347 c = true :=
  split24_of_sym 346 (fun x => odd_ne x 173) c h6 hr (sym c hr hb)

end MailletSplitP347

#print axioms MailletSplitP347.units_ok
#print axioms MailletSplitP347.all_pairs
#print axioms MailletSplitP347.split24

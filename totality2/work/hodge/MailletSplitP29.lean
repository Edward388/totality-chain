/-
  hodge/MailletSplitP29.lean — T41 (goals G529b, G526b at p = 29): balanced characters of degree 29 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert29 and hodge/MailletSplit; the units 1 ≤ t ≤ 14 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert29
import hodge.MailletSplit

namespace MailletSplitP29
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 14).all (fun t => (FermatPrime.units 29).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 29) = true) (hb : Indecomp.bal 29 c = true) : Sym 29 c :=
  sym_of_all 14 c (MailletCert29.pairs c (inR_all 29 c hr) (bal_half 29 14 units_ok c hb))

/-- Every balanced list with entries in (0, 29) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 29) = true) (hb : Indecomp.bal 29 c = true) :
    PairsSplit.allPairs 29 (c.length + 1) c = true :=
  pairs_of_sym 29 (fun x => odd_ne x 14) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 29) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 29) = true)
    (hb : Indecomp.bal 29 c = true) : Split24.has24 29 c = true :=
  split24_of_sym 28 (fun x => odd_ne x 14) c h6 hr (sym c hr hb)

end MailletSplitP29

#print axioms MailletSplitP29.units_ok
#print axioms MailletSplitP29.all_pairs
#print axioms MailletSplitP29.split24

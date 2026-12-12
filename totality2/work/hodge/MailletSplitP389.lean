/-
  hodge/MailletSplitP389.lean — T41 (goals G529b, G526b at p = 389): balanced characters of degree 389 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert389 and hodge/MailletSplit; the units 1 ≤ t ≤ 194 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert389
import hodge.MailletSplit

namespace MailletSplitP389
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 194).all (fun t => (FermatPrime.units 389).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 389) = true) (hb : Indecomp.bal 389 c = true) : Sym 389 c :=
  sym_of_all 194 c (MailletCert389.pairs c (inR_all 389 c hr) (bal_half 389 194 units_ok c hb))

/-- Every balanced list with entries in (0, 389) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 389) = true) (hb : Indecomp.bal 389 c = true) :
    PairsSplit.allPairs 389 (c.length + 1) c = true :=
  pairs_of_sym 389 (fun x => odd_ne x 194) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 389) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 389) = true)
    (hb : Indecomp.bal 389 c = true) : Split24.has24 389 c = true :=
  split24_of_sym 388 (fun x => odd_ne x 194) c h6 hr (sym c hr hb)

end MailletSplitP389

#print axioms MailletSplitP389.units_ok
#print axioms MailletSplitP389.all_pairs
#print axioms MailletSplitP389.split24

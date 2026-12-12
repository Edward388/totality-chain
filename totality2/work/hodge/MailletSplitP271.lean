/-
  hodge/MailletSplitP271.lean — T41 (goals G529b, G526b at p = 271): balanced characters of degree 271 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert271 and hodge/MailletSplit; the units 1 ≤ t ≤ 135 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert271
import hodge.MailletSplit

namespace MailletSplitP271
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 135).all (fun t => (FermatPrime.units 271).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 271) = true) (hb : Indecomp.bal 271 c = true) : Sym 271 c :=
  sym_of_all 135 c (MailletCert271.pairs c (inR_all 271 c hr) (bal_half 271 135 units_ok c hb))

/-- Every balanced list with entries in (0, 271) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 271) = true) (hb : Indecomp.bal 271 c = true) :
    PairsSplit.allPairs 271 (c.length + 1) c = true :=
  pairs_of_sym 271 (fun x => odd_ne x 135) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 271) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 271) = true)
    (hb : Indecomp.bal 271 c = true) : Split24.has24 271 c = true :=
  split24_of_sym 270 (fun x => odd_ne x 135) c h6 hr (sym c hr hb)

end MailletSplitP271

#print axioms MailletSplitP271.units_ok
#print axioms MailletSplitP271.all_pairs
#print axioms MailletSplitP271.split24

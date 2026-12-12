/-
  hodge/MailletSplitP383.lean — T41 (goals G529b, G526b at p = 383): balanced characters of degree 383 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert383 and hodge/MailletSplit; the units 1 ≤ t ≤ 191 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert383
import hodge.MailletSplit

namespace MailletSplitP383
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 191).all (fun t => (FermatPrime.units 383).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 383) = true) (hb : Indecomp.bal 383 c = true) : Sym 383 c :=
  sym_of_all 191 c (MailletCert383.pairs c (inR_all 383 c hr) (bal_half 383 191 units_ok c hb))

/-- Every balanced list with entries in (0, 383) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 383) = true) (hb : Indecomp.bal 383 c = true) :
    PairsSplit.allPairs 383 (c.length + 1) c = true :=
  pairs_of_sym 383 (fun x => odd_ne x 191) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 383) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 383) = true)
    (hb : Indecomp.bal 383 c = true) : Split24.has24 383 c = true :=
  split24_of_sym 382 (fun x => odd_ne x 191) c h6 hr (sym c hr hb)

end MailletSplitP383

#print axioms MailletSplitP383.units_ok
#print axioms MailletSplitP383.all_pairs
#print axioms MailletSplitP383.split24

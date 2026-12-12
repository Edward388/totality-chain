/-
  hodge/MailletSplitP191.lean — T41 (goals G529b, G526b at p = 191): balanced characters of degree 191 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert191 and hodge/MailletSplit; the units 1 ≤ t ≤ 95 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert191
import hodge.MailletSplit

namespace MailletSplitP191
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 95).all (fun t => (FermatPrime.units 191).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 191) = true) (hb : Indecomp.bal 191 c = true) : Sym 191 c :=
  sym_of_all 95 c (MailletCert191.pairs c (inR_all 191 c hr) (bal_half 191 95 units_ok c hb))

/-- Every balanced list with entries in (0, 191) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 191) = true) (hb : Indecomp.bal 191 c = true) :
    PairsSplit.allPairs 191 (c.length + 1) c = true :=
  pairs_of_sym 191 (fun x => odd_ne x 95) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 191) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 191) = true)
    (hb : Indecomp.bal 191 c = true) : Split24.has24 191 c = true :=
  split24_of_sym 190 (fun x => odd_ne x 95) c h6 hr (sym c hr hb)

end MailletSplitP191

#print axioms MailletSplitP191.units_ok
#print axioms MailletSplitP191.all_pairs
#print axioms MailletSplitP191.split24

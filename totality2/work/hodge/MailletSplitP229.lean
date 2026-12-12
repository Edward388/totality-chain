/-
  hodge/MailletSplitP229.lean — T41 (goals G529b, G526b at p = 229): balanced characters of degree 229 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert229 and hodge/MailletSplit; the units 1 ≤ t ≤ 114 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert229
import hodge.MailletSplit

namespace MailletSplitP229
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 114).all (fun t => (FermatPrime.units 229).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 229) = true) (hb : Indecomp.bal 229 c = true) : Sym 229 c :=
  sym_of_all 114 c (MailletCert229.pairs c (inR_all 229 c hr) (bal_half 229 114 units_ok c hb))

/-- Every balanced list with entries in (0, 229) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 229) = true) (hb : Indecomp.bal 229 c = true) :
    PairsSplit.allPairs 229 (c.length + 1) c = true :=
  pairs_of_sym 229 (fun x => odd_ne x 114) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 229) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 229) = true)
    (hb : Indecomp.bal 229 c = true) : Split24.has24 229 c = true :=
  split24_of_sym 228 (fun x => odd_ne x 114) c h6 hr (sym c hr hb)

end MailletSplitP229

#print axioms MailletSplitP229.units_ok
#print axioms MailletSplitP229.all_pairs
#print axioms MailletSplitP229.split24

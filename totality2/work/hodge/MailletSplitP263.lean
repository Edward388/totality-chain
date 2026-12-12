/-
  hodge/MailletSplitP263.lean — T41 (goals G529b, G526b at p = 263): balanced characters of degree 263 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert263 and hodge/MailletSplit; the units 1 ≤ t ≤ 131 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert263
import hodge.MailletSplit

namespace MailletSplitP263
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 131).all (fun t => (FermatPrime.units 263).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 263) = true) (hb : Indecomp.bal 263 c = true) : Sym 263 c :=
  sym_of_all 131 c (MailletCert263.pairs c (inR_all 263 c hr) (bal_half 263 131 units_ok c hb))

/-- Every balanced list with entries in (0, 263) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 263) = true) (hb : Indecomp.bal 263 c = true) :
    PairsSplit.allPairs 263 (c.length + 1) c = true :=
  pairs_of_sym 263 (fun x => odd_ne x 131) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 263) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 263) = true)
    (hb : Indecomp.bal 263 c = true) : Split24.has24 263 c = true :=
  split24_of_sym 262 (fun x => odd_ne x 131) c h6 hr (sym c hr hb)

end MailletSplitP263

#print axioms MailletSplitP263.units_ok
#print axioms MailletSplitP263.all_pairs
#print axioms MailletSplitP263.split24

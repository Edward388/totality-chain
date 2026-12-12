/-
  hodge/MailletSplitP193.lean — T41 (goals G529b, G526b at p = 193): balanced characters of degree 193 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert193 and hodge/MailletSplit; the units 1 ≤ t ≤ 96 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert193
import hodge.MailletSplit

namespace MailletSplitP193
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 96).all (fun t => (FermatPrime.units 193).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 193) = true) (hb : Indecomp.bal 193 c = true) : Sym 193 c :=
  sym_of_all 96 c (MailletCert193.pairs c (inR_all 193 c hr) (bal_half 193 96 units_ok c hb))

/-- Every balanced list with entries in (0, 193) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 193) = true) (hb : Indecomp.bal 193 c = true) :
    PairsSplit.allPairs 193 (c.length + 1) c = true :=
  pairs_of_sym 193 (fun x => odd_ne x 96) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 193) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 193) = true)
    (hb : Indecomp.bal 193 c = true) : Split24.has24 193 c = true :=
  split24_of_sym 192 (fun x => odd_ne x 96) c h6 hr (sym c hr hb)

end MailletSplitP193

#print axioms MailletSplitP193.units_ok
#print axioms MailletSplitP193.all_pairs
#print axioms MailletSplitP193.split24

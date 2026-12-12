/-
  hodge/MailletSplitP311.lean — T41 (goals G529b, G526b at p = 311): balanced characters of degree 311 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert311 and hodge/MailletSplit; the units 1 ≤ t ≤ 155 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert311
import hodge.MailletSplit

namespace MailletSplitP311
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 155).all (fun t => (FermatPrime.units 311).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 311) = true) (hb : Indecomp.bal 311 c = true) : Sym 311 c :=
  sym_of_all 155 c (MailletCert311.pairs c (inR_all 311 c hr) (bal_half 311 155 units_ok c hb))

/-- Every balanced list with entries in (0, 311) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 311) = true) (hb : Indecomp.bal 311 c = true) :
    PairsSplit.allPairs 311 (c.length + 1) c = true :=
  pairs_of_sym 311 (fun x => odd_ne x 155) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 311) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 311) = true)
    (hb : Indecomp.bal 311 c = true) : Split24.has24 311 c = true :=
  split24_of_sym 310 (fun x => odd_ne x 155) c h6 hr (sym c hr hb)

end MailletSplitP311

#print axioms MailletSplitP311.units_ok
#print axioms MailletSplitP311.all_pairs
#print axioms MailletSplitP311.split24

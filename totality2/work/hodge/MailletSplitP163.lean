/-
  hodge/MailletSplitP163.lean — T41 (goals G529b, G526b at p = 163): balanced characters of degree 163 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert163 and hodge/MailletSplit; the units 1 ≤ t ≤ 81 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert163
import hodge.MailletSplit

namespace MailletSplitP163
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 81).all (fun t => (FermatPrime.units 163).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 163) = true) (hb : Indecomp.bal 163 c = true) : Sym 163 c :=
  sym_of_all 81 c (MailletCert163.pairs c (inR_all 163 c hr) (bal_half 163 81 units_ok c hb))

/-- Every balanced list with entries in (0, 163) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 163) = true) (hb : Indecomp.bal 163 c = true) :
    PairsSplit.allPairs 163 (c.length + 1) c = true :=
  pairs_of_sym 163 (fun x => odd_ne x 81) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 163) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 163) = true)
    (hb : Indecomp.bal 163 c = true) : Split24.has24 163 c = true :=
  split24_of_sym 162 (fun x => odd_ne x 81) c h6 hr (sym c hr hb)

end MailletSplitP163

#print axioms MailletSplitP163.units_ok
#print axioms MailletSplitP163.all_pairs
#print axioms MailletSplitP163.split24

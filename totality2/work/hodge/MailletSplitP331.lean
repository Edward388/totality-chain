/-
  hodge/MailletSplitP331.lean — T41 (goals G529b, G526b at p = 331): balanced characters of degree 331 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert331 and hodge/MailletSplit; the units 1 ≤ t ≤ 165 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert331
import hodge.MailletSplit

namespace MailletSplitP331
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 165).all (fun t => (FermatPrime.units 331).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 331) = true) (hb : Indecomp.bal 331 c = true) : Sym 331 c :=
  sym_of_all 165 c (MailletCert331.pairs c (inR_all 331 c hr) (bal_half 331 165 units_ok c hb))

/-- Every balanced list with entries in (0, 331) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 331) = true) (hb : Indecomp.bal 331 c = true) :
    PairsSplit.allPairs 331 (c.length + 1) c = true :=
  pairs_of_sym 331 (fun x => odd_ne x 165) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 331) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 331) = true)
    (hb : Indecomp.bal 331 c = true) : Split24.has24 331 c = true :=
  split24_of_sym 330 (fun x => odd_ne x 165) c h6 hr (sym c hr hb)

end MailletSplitP331

#print axioms MailletSplitP331.units_ok
#print axioms MailletSplitP331.all_pairs
#print axioms MailletSplitP331.split24

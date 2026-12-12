/-
  hodge/MailletSplitP173.lean — T41 (goals G529b, G526b at p = 173): balanced characters of degree 173 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert173 and hodge/MailletSplit; the units 1 ≤ t ≤ 86 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert173
import hodge.MailletSplit

namespace MailletSplitP173
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 86).all (fun t => (FermatPrime.units 173).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 173) = true) (hb : Indecomp.bal 173 c = true) : Sym 173 c :=
  sym_of_all 86 c (MailletCert173.pairs c (inR_all 173 c hr) (bal_half 173 86 units_ok c hb))

/-- Every balanced list with entries in (0, 173) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 173) = true) (hb : Indecomp.bal 173 c = true) :
    PairsSplit.allPairs 173 (c.length + 1) c = true :=
  pairs_of_sym 173 (fun x => odd_ne x 86) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 173) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 173) = true)
    (hb : Indecomp.bal 173 c = true) : Split24.has24 173 c = true :=
  split24_of_sym 172 (fun x => odd_ne x 86) c h6 hr (sym c hr hb)

end MailletSplitP173

#print axioms MailletSplitP173.units_ok
#print axioms MailletSplitP173.all_pairs
#print axioms MailletSplitP173.split24

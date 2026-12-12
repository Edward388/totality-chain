/-
  hodge/MailletSplitP47.lean — T41 (goals G529b, G526b at p = 47): balanced characters of degree 47 are unions of
  complementary pairs at every length (PairsSplit.allPairs), and length-6 ones have a 2 + 4 split. From the Maillet
  certificate MailletCert47 and hodge/MailletSplit; the units 1 ≤ t ≤ 23 are checked by rfl. Lean 4 core.
-/
import hodge.MailletCert47
import hodge.MailletSplit

namespace MailletSplitP47
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 23).all (fun t => (FermatPrime.units 47).contains t) = true := rfl

theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 47) = true) (hb : Indecomp.bal 47 c = true) : Sym 47 c :=
  sym_of_all 23 c (MailletCert47.pairs c (inR_all 47 c hr) (bal_half 47 23 units_ok c hb))

/-- Every balanced list with entries in (0, 47) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 47) = true) (hb : Indecomp.bal 47 c = true) :
    PairsSplit.allPairs 47 (c.length + 1) c = true :=
  pairs_of_sym 47 (fun x => odd_ne x 23) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 47) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 47) = true)
    (hb : Indecomp.bal 47 c = true) : Split24.has24 47 c = true :=
  split24_of_sym 46 (fun x => odd_ne x 23) c h6 hr (sym c hr hb)

end MailletSplitP47

#print axioms MailletSplitP47.units_ok
#print axioms MailletSplitP47.all_pairs
#print axioms MailletSplitP47.split24

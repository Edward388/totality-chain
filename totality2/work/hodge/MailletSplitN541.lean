/-
  hodge/MailletSplitN541.lean — T41 (goals G529b, G526b at p = 541): balanced characters of degree 541 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg541 and hodge/MailletSplit; the units 1 ≤ t ≤ 270 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg541
import hodge.MailletSplit

namespace MailletSplitN541
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 270).all (fun t => (FermatPrime.units 541).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 541) = true) (hb : Indecomp.bal 541 c = true) : Sym 541 c :=
  sym_of_all 270 c (MailletNeg541.pairs c (inR_all 541 c hr) (bal_half 541 270 units_ok c hb))

/-- Every balanced list with entries in (0, 541) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 541) = true) (hb : Indecomp.bal 541 c = true) :
    PairsSplit.allPairs 541 (c.length + 1) c = true :=
  pairs_of_sym 541 (fun x => odd_ne x 270) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 541) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 541) = true)
    (hb : Indecomp.bal 541 c = true) : Split24.has24 541 c = true :=
  split24_of_sym 540 (fun x => odd_ne x 270) c h6 hr (sym c hr hb)

end MailletSplitN541

#print axioms MailletSplitN541.units_ok
#print axioms MailletSplitN541.sym
#print axioms MailletSplitN541.all_pairs
#print axioms MailletSplitN541.split24

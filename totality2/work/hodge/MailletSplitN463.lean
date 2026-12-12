/-
  hodge/MailletSplitN463.lean — T41 (goals G529b, G526b at p = 463): balanced characters of degree 463 are unions
  of complementary pairs (PairsSplit.allPairs) and length-6 ones split as 2 + 4, from the negacyclic certificate
  MailletNeg463 and hodge/MailletSplit; the units 1 ≤ t ≤ 231 are checked by rfl. Lean 4 core.
-/
import hodge.MailletNeg463
import hodge.MailletSplit

namespace MailletSplitN463
open MailletBridge MailletSplit

set_option maxRecDepth 100000 in
theorem units_ok : (rng 1 231).all (fun t => (FermatPrime.units 463).contains t) = true := rfl

set_option maxRecDepth 100000 in
theorem sym (c : List Nat) (hr : c.all (PairsSplit.inR 463) = true) (hb : Indecomp.bal 463 c = true) : Sym 463 c :=
  sym_of_all 231 c (MailletNeg463.pairs c (inR_all 463 c hr) (bal_half 463 231 units_ok c hb))

/-- Every balanced list with entries in (0, 463) is a union of complementary pairs. -/
theorem all_pairs (c : List Nat) (hr : c.all (PairsSplit.inR 463) = true) (hb : Indecomp.bal 463 c = true) :
    PairsSplit.allPairs 463 (c.length + 1) c = true :=
  pairs_of_sym 463 (fun x => odd_ne x 231) c.length c (Nat.le_refl _) hr (sym c hr hb)

/-- Every balanced 6-list with entries in (0, 463) has a 2 + 4 split. -/
theorem split24 (c : List Nat) (h6 : c.length = 6) (hr : c.all (PairsSplit.inR 463) = true)
    (hb : Indecomp.bal 463 c = true) : Split24.has24 463 c = true :=
  split24_of_sym 462 (fun x => odd_ne x 231) c h6 hr (sym c hr hb)

end MailletSplitN463

#print axioms MailletSplitN463.units_ok
#print axioms MailletSplitN463.sym
#print axioms MailletSplitN463.all_pairs
#print axioms MailletSplitN463.split24

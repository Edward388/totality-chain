/-
  hodge/PairsHalf.lean — T41 cycle 1428 (goal G822 — done): a union of complementary pairs in odd degree has exactly
  half of its entries above m/2, for the identity and every Galois twist. For m = 2j + 3 and entries in (0, m):
    pairs_half        allPairs m f c ⇒ 2·#{a ∈ c : 2a ≥ m} = |c|
    pairs_twist_half  allPairs m f c, gcd(t, m) = 1 ⇒ 2·#{a ∈ t·c : 2a ≥ m} = |c|
  (pairs give balance by PairsSplit.bal_of_pairs; then HalfBig.half_big and TwistHalf.twist_half).

  Lean 4 core plus hodge/PairsSplit, hodge/HalfBig, hodge/TwistHalf.
-/
import hodge.PairsSplit
import hodge.HalfBig
import hodge.TwistHalf

namespace PairsHalf
open PairsSplit HalfBig

theorem pairs_half (j f : Nat) (c : List Nat) (hr : c.all (inR (2 * j + 3)) = true)
    (hp : allPairs (2 * j + 3) f c = true) : 2 * big (2 * j + 3) c = c.length :=
  half_big j c hr (bal_of_pairs (2 * j + 2) f c hr hp)

theorem pairs_twist_half (j f t : Nat) (c : List Nat) (ht : Nat.gcd t (2 * j + 3) = 1)
    (hr : c.all (inR (2 * j + 3)) = true) (hp : allPairs (2 * j + 3) f c = true) :
    2 * big (2 * j + 3) (GaloisOrbit.twist (2 * j + 3) t c) = c.length :=
  TwistHalf.twist_half j t c ht hr (bal_of_pairs (2 * j + 2) f c hr hp)

end PairsHalf

#print axioms PairsHalf.pairs_half
#print axioms PairsHalf.pairs_twist_half

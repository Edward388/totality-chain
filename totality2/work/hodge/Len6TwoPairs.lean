/-
  hodge/Len6TwoPairs.lean — T41 cycle 1375 (goal G811 — done): a balanced length-6 character containing two
  complementary pairs is three complementary pairs, every m ≥ 2. If |c| = 6, entries in (0, m), c balanced, c
  contains x and m − x, and the rest contains y and m − y, then
    len6_two_pairs   the last two entries u, v satisfy u + v = m
  (PairPeel.pair_peel on the first pair, then Len4OnePair on the balanced length-4 rest). For G529b (length 6) the
  open part is: every balanced length-6 character of prime degree contains two disjoint complementary pairs.

  Lean 4 core plus hodge/Len4OnePair.
-/
import hodge.Len4OnePair

namespace Len6TwoPairs
open Indecomp PairsSplit

theorem len6_two_pairs (m' x y : Nat) (c : List Nat) (hm : 1 < m' + 1) (hlen : c.length = 6)
    (hr : c.all (inR (m' + 1)) = true) (hb : bal (m' + 1) c = true) (hx0 : 0 < x) (hxm : x < m' + 1)
    (h1 : c.contains x = true) (h2 : (c.erase x).contains (m' + 1 - x) = true)
    (hy0 : 0 < y) (hym : y < m' + 1)
    (h3 : ((c.erase x).erase (m' + 1 - x)).contains y = true)
    (h4 : (((c.erase x).erase (m' + 1 - x)).erase y).contains (m' + 1 - y) = true) :
    ∃ u v, (((c.erase x).erase (m' + 1 - x)).erase y).erase (m' + 1 - y) = [u, v] ∧ u + v = m' + 1 := by
  have hp := PairPeel.pair_peel m' x c hb hx0 hxm h1 h2
  have l1 := len_erase x c h1
  have l2 := len_erase (m' + 1 - x) (c.erase x) h2
  have hrr := all_erase _ (m' + 1 - x) _ (all_erase _ x c hr)
  have l1' : (c.erase x).length + 1 = 5 + 1 := by rw [l1, hlen]
  rw [Nat.succ.inj l1'] at l2
  have e4 : ((c.erase x).erase (m' + 1 - x)).length = 4 := Nat.succ.inj l2
  exact Len4OnePair.len4_one_pair m' y _ hm e4 hrr hp hy0 hym h3 h4

end Len6TwoPairs

#print axioms Len6TwoPairs.len6_two_pairs

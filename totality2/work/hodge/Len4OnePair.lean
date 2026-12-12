/-
  hodge/Len4OnePair.lean — T41 cycle 1373 (goal G810 — done): a balanced length-4 character containing one
  complementary pair is two complementary pairs, every m ≥ 2. If |c| = 4, the entries lie in (0, m), c is balanced,
  contains x and (after removing x) m − x, then
    len4_one_pair   the remaining two entries u, v satisfy u + v = m
  (PairPeel.pair_peel, then Len2Pair.len2_pair). So for length 4 the whole question "two pairs?" is whether one
  complementary pair occurs.

  Lean 4 core plus hodge/PairPeel, hodge/Len2Pair.
-/
import hodge.PairPeel
import hodge.Len2Pair

namespace Len4OnePair
open Indecomp PairsSplit

theorem len4_one_pair (m' x : Nat) (c : List Nat) (hm : 1 < m' + 1) (hlen : c.length = 4)
    (hr : c.all (inR (m' + 1)) = true) (hb : bal (m' + 1) c = true) (hx0 : 0 < x) (hxm : x < m' + 1)
    (h1 : c.contains x = true) (h2 : (c.erase x).contains (m' + 1 - x) = true) :
    ∃ u v, (c.erase x).erase (m' + 1 - x) = [u, v] ∧ u + v = m' + 1 := by
  have hp := PairPeel.pair_peel m' x c hb hx0 hxm h1 h2
  have l1 := len_erase x c h1
  have l2 := len_erase (m' + 1 - x) (c.erase x) h2
  have hrr := all_erase _ (m' + 1 - x) _ (all_erase _ x c hr)
  generalize (c.erase x).erase (m' + 1 - x) = r at hp l2 hrr ⊢
  have l1' : (c.erase x).length + 1 = 3 + 1 := by rw [l1, hlen]
  rw [Nat.succ.inj l1'] at l2
  have e2 : r.length = 2 := Nat.succ.inj l2
  cases r with
  | nil => exact Nat.noConfusion e2
  | cons u r2 =>
    cases r2 with
    | nil => exact Nat.noConfusion (Nat.succ.inj e2)
    | cons v r3 =>
      cases r3 with
      | cons w r4 => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e2))
      | nil =>
        have hu : (inR (m' + 1) u && (inR (m' + 1) v && true)) = true := hrr
        have hum : u < m' + 1 := Nat.le_of_ble_eq_true (andR (andL hu))
        have hvm : v < m' + 1 := Nat.le_of_ble_eq_true (andR (andL (andR hu)))
        exact ⟨u, v, rfl, Len2Pair.len2_pair (m' + 1) u v hm hum hvm hp⟩

end Len4OnePair

#print axioms Len4OnePair.len4_one_pair

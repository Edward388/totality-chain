/-
  hodge/PairTwist.lean — T41 cycle 1381 (goal G814 — done): the Galois twist preserves complementary pairs, every m.
  For gcd(t, m) = 1 and 0 < x < m:
    twist_pos    0 < ⟨tx⟩_m
    twist_pair   ⟨t(m − x)⟩_m = m − ⟨tx⟩_m
  so t maps the pair {x, m − x} to the pair {⟨tx⟩, m − ⟨tx⟩} with both entries in (0, m): whether a character is a
  union of complementary pairs depends only on its Galois orbit (one representative per orbit suffices for the
  three-pairs certificates).

  Lean 4 core plus hodge/PairsSplit (pair_mod).
-/
import hodge.PairsSplit

namespace PairTwist
open PairsSplit

theorem twist_pos (m' t x : Nat) (hg : Nat.gcd t (m' + 1) = 1) (hx0 : 0 < x) (hxm : x < m' + 1) :
    0 < (t * x) % (m' + 1) := by
  have pm := pair_mod m' t x hg hx0 hxm
  have hb : (t * (m' + 1 - x)) % (m' + 1) < m' + 1 := by
    rw [← ESChain.rem_eq_mod]; exact QRChain.rem_lt' m' _
  cases e : (t * x) % (m' + 1) with
  | succ k => exact Nat.succ_pos k
  | zero =>
    rw [e, Nat.zero_add] at pm
    rw [pm] at hb
    exact absurd hb (Nat.lt_irrefl _)

theorem twist_pair (m' t x : Nat) (hg : Nat.gcd t (m' + 1) = 1) (hx0 : 0 < x) (hxm : x < m' + 1) :
    (t * (m' + 1 - x)) % (m' + 1) = m' + 1 - (t * x) % (m' + 1) := by
  have pm := pair_mod m' t x hg hx0 hxm
  generalize (t * x) % (m' + 1) = A at pm ⊢
  generalize (t * (m' + 1 - x)) % (m' + 1) = B at pm ⊢
  rw [← pm, Nat.add_comm A B, ModHand.add_sub' B A]

end PairTwist

#print axioms PairTwist.twist_pos
#print axioms PairTwist.twist_pair

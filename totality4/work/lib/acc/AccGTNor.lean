/-
  lib/acc/AccGTNor.lean — T46 shared library, P vs NP cell 5' (round 1672, route (n1)): the zero test of an ACC gate on
  the Grolmusz–Tardos restricted input. In xx B L ch y every position of block r that the mask ch r leaves out reads
  the dummy class L, whose value is true (zL_dummy). So a gate whose weight vector a is positive at an unmasked position
  of some block has a positive weighted sum on every point of the cube (nor_kill), and its zero test [sum = 0] is the
  constant false there (nor_zero). This is the kill relation for the NOR part of a gate h s = g (s mod m, [s = 0]).
    linF_ge, zL_dummy, xx_unmasked, nor_kill, nor_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTExp
namespace LibAccGTNor
set_option autoImplicit false
open LibAccGTClust (linF bv)
open LibAccGTMask (maskAt)
open LibAccGTSigma (sg sg_blk)
open LibAccGTIter (ltB ltB_false lt_succ_cases)
open LibAccGTExp (zL xx)

/-- one summand is at most the weighted sum. -/
theorem linF_ge (a : Nat → Nat) (x : Nat → Bool) : ∀ N n, n < N → a n * bv (x n) ≤ linF a x N
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | N + 1, n, h => by
    show a n * bv (x n) ≤ linF a x N + a N * bv (x N)
    cases lt_succ_cases h with
    | inl e => rw [e]; exact Nat.le_add_left _ _
    | inr h' => exact Nat.le_trans (linF_ge a x N n h') (Nat.le_add_right _ _)

theorem zL_dummy (L : Nat) (y : List Bool) : zL L y L = true := by
  unfold zL
  rw [ltB_false L L (Nat.le_refl L)]
  rfl

theorem xx_unmasked (B L : Nat) (ch : Nat → List Bool) (y : List Bool) (r u : Nat) (hu : u < B)
    (hm : maskAt (ch r) u = false) : xx B L ch y (B * r + u) = true := by
  show zL L y (sg B L ch (B * r + u)) = true
  rw [sg_blk B L ch r u hu, hm]
  exact zL_dummy L y

/-- **a gate reading an unmasked position has a positive sum on the whole cube.** -/
theorem nor_kill (B L : Nat) (ch : Nat → List Bool) (y : List Bool) (a : Nat → Nat) (r u : Nat) (hr : r < L)
    (hu : u < B) (hm : maskAt (ch r) u = false) (ha : 0 < a (B * r + u)) : 0 < linF a (xx B L ch y) (B * L) := by
  have h1 : B * (r + 1) ≤ B * L := Nat.mul_le_mul_left B hr
  rw [Nat.mul_succ] at h1
  have hn : B * r + u < B * L := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu (B * r)) h1
  have h2 := linF_ge a (xx B L ch y) (B * L) (B * r + u) hn
  rw [xx_unmasked B L ch y r u hu hm] at h2
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha (Nat.le_of_eq (Nat.mul_one _).symm)) h2

/-- **so its zero test is the constant false on the cube.** -/
theorem nor_zero (B L : Nat) (ch : Nat → List Bool) (y : List Bool) (a : Nat → Nat) (r u : Nat) (hr : r < L)
    (hu : u < B) (hm : maskAt (ch r) u = false) (ha : 0 < a (B * r + u)) :
    Nat.beq (linF a (xx B L ch y) (B * L)) 0 = false :=
  LibAccGTBlock.beq_ne (Nat.ne_of_gt (nor_kill B L ch y a r u hr hu hm ha))

end LibAccGTNor

#print axioms LibAccGTNor.linF_ge
#print axioms LibAccGTNor.zL_dummy
#print axioms LibAccGTNor.xx_unmasked
#print axioms LibAccGTNor.nor_kill
#print axioms LibAccGTNor.nor_zero

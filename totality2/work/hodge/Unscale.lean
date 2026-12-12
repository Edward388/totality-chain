/-
  hodge/Unscale.lean — T41 cycle 869 (goal G578): the converse of ScaleBal. If every unit of m is a unit of d·m
  (true e.g. when every prime factor of d divides m, as for d = 2, m even, or d = 3, 3 | m), then
    bal (d·m) (d·c) ⇒ bal m c.
  So scaling is an equivalence in those cases: the Pieces5Scale seeds at m = 70, 72, 48 and their scalings at
  m = 140, 144 have the same balance status.

  Lean 4 core plus hodge/ScaleBal (tsum_scale, scl), hodge/TwistBal (all_fr_intro, all_fr_elim), hodge/HalfGeneral.
-/
import hodge.ScaleBal

namespace Unscale
open Indecomp HalfGeneral TwistBal ScaleBal

theorem mul_cancel (d x y : Nat) (hd : 0 < d) (h : d * x = d * y) : x = y :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h) hd) (Nat.le_of_mul_le_mul_left (Nat.le_of_eq h.symm) hd)

theorem unscale_bal (d m : Nat) (hd : 0 < d) (hm : 0 < m) (c : List Nat)
    (hu : ∀ t, Nat.gcd t m = 1 → Nat.gcd t (d * m) = 1)
    (hb : bal (d * m) (scl d c) = true) : bal m c = true := by
  unfold bal FermatPrime.units at *
  apply all_fr_intro
  intro t ht hp
  have hg : Nat.gcd t m = 1 := Nat.eq_of_beq_eq_true hp
  have htdm : t < d * m := Nat.lt_of_lt_of_le ht (by
    have := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hd)
    rw [Nat.one_mul] at this; exact this)
  have e := Nat.eq_of_beq_eq_true (all_fr_elim _ _ (d * m) hb t htdm (by rw [hu t hg]; rfl))
  rw [tsum_scale d m t hd hm, show (scl d c).length = c.length from APPairIrrGen.length_map' _ c] at e
  have e2 : d * (tsum m t c + tsum m t c) = d * (c.length * m) := by
    have : d * tsum m t c + d * tsum m t c = c.length * (d * m) := e
    rw [show d * (tsum m t c + tsum m t c) = d * tsum m t c + d * tsum m t c by lib_nat, this]; lib_nat
  rw [mul_cancel d _ _ hd e2]; exact beq_self _

end Unscale

#print axioms Unscale.mul_cancel
#print axioms Unscale.unscale_bal

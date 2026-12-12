/-
  hodge/ScaleBal.lean — T41 cycle 732 (goal G445): scaling a balanced character, c balanced for m ⇒ d·c balanced
  for d·m (every d > 0). So the sporadic length-3 characters at m = 14 (e.g. [1, 9, 11]) give [2, 18, 22] at 28,
  [4, 36, 44] at 56, … (as in the computed lists).

  Lean 4 core plus hodge/HalfUnitsIff, hodge/UnitMul (gcd_dvd, one_of_dvd_one, unit_mul), hodge/APPair1 (dvd_gcd),
  hodge/TwistBal (mul_mod_right, all_fr_intro, all_fr_elim), hodge/GcdHand (div_mod), hodge/ModHand.
    mod_scale    (d·y) mod (d·m) = d·(y mod m)
    gcd_down     gcd t (d·m) = 1 ⇒ gcd t m = 1
    tsum_red     T_t(c) = T_{t mod m}(c)  (mod m)
    tsum_scale   T^{dm}_t(d·c) = d·T^m_t(c)
    scale_bal    bal m c ⇒ bal (d·m) (d·c)
-/
import hodge.HalfUnitsIff

namespace ScaleBal
open FTAChain Indecomp HalfGeneral GcdHand ModHand TwistBal UnitMul

theorem mod_scale (d m y : Nat) (hd : 0 < d) (hm : 0 < m) : (d * y) % (d * m) = d * (y % m) := by
  have ⟨q, hq⟩ := div_mod m hm (y + 1) y (Nat.lt_succ_self y)
  have hr : y % m < m := Nat.mod_lt _ hm
  have hdm : 0 < d * m := Nat.mul_pos hd hm
  have e : d * y = d * (y % m) + q * (d * m) := by
    have : d * y = d * (y % m + m * q) := by rw [← hq]
    rw [this]; lib_nat
  rw [e, add_mul_mod' _ _ hdm]
  exact mod_lt' _ _ (Nat.mul_lt_mul_of_pos_left hr hd)

theorem gcd_down (t d m : Nat) (h : Nat.gcd t (d * m) = 1) : Nat.gcd t m = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd t m
  generalize Nat.gcd t m = g at hi hj ⊢
  have ⟨c, hc⟩ := APPair1.dvd_gcd g t (d * m) ⟨i, hi⟩ ⟨d * j, by rw [hj]; lib_nat⟩
  rw [h] at hc
  exact one_of_dvd_one g c hc

theorem tsum_red (m t : Nat) (hm : 0 < m) : ∀ c, tsum m t c = tsum m (t % m) c
  | [] => rfl
  | x :: c => by
    show (t * x) % m + tsum m t c = ((t % m) * x) % m + tsum m (t % m) c
    rw [tsum_red m t hm c, Nat.mul_comm (t % m) x, mul_mod_right x t m hm, Nat.mul_comm x t]

def scl (d : Nat) (c : List Nat) : List Nat := c.map (fun x => d * x)

theorem tsum_scale (d m t : Nat) (hd : 0 < d) (hm : 0 < m) : ∀ c,
    tsum (d * m) t (scl d c) = d * tsum m t c
  | [] => rfl
  | x :: c => by
    show (t * (d * x)) % (d * m) + tsum (d * m) t (scl d c) = d * ((t * x) % m + tsum m t c)
    rw [tsum_scale d m t hd hm c, show t * (d * x) = d * (t * x) by lib_nat, mod_scale d m _ hd hm]
    lib_nat

theorem scale_bal (d m : Nat) (hd : 0 < d) (hm : 0 < m) (c : List Nat) (hb : bal m c = true) :
    bal (d * m) (scl d c) = true := by
  unfold bal FermatPrime.units at *
  apply all_fr_intro
  intro t _ hp
  have hg : Nat.gcd t (d * m) = 1 := Nat.eq_of_beq_eq_true hp
  have hgm := gcd_down t d m hg
  have hu : Nat.gcd ((1 * t) % m) m = 1 := unit_mul 1 t m hm (APPairIrrGen.gcd_one m) hgm
  rw [Nat.one_mul] at hu
  have h1 := Nat.eq_of_beq_eq_true (all_fr_elim _ _ m hb (t % m) (Nat.mod_lt _ hm) (by rw [hu]; rfl))
  rw [← tsum_red m t hm] at h1
  show Nat.beq (tsum (d * m) t (scl d c) + tsum (d * m) t (scl d c)) ((scl d c).length * (d * m)) = true
  rw [tsum_scale d m t hd hm, show (scl d c).length = c.length from APPairIrrGen.length_map' _ c]
  have e : d * tsum m t c + d * tsum m t c = d * (tsum m t c + tsum m t c) := by lib_nat
  have e2 : c.length * (d * m) = d * (c.length * m) := by lib_nat
  rw [e, e2, h1]; exact beq_self _

theorem ex28 : bal 28 [2, 18, 22] = true := scale_bal 2 14 (Nat.succ_pos 1) (Nat.succ_pos 13) [1, 9, 11] rfl

end ScaleBal

#print axioms ScaleBal.mod_scale
#print axioms ScaleBal.gcd_down
#print axioms ScaleBal.tsum_red
#print axioms ScaleBal.tsum_scale
#print axioms ScaleBal.scale_bal
#print axioms ScaleBal.ex28

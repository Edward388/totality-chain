/-
  lib/Eta22Theta.lean — T46 shared library (G2103, for agent1 T51 (a), LANGLANDS_LOG 08:22): the weight-1 identity
      η(2z)η(22z) = ½(θ_[1,0,11] − θ_[3,2,4])
  checked by the kernel for the coefficients of q¹ … q⁵⁹: 2·[q^(n−1)]Π(1 − q^{2k})(1 − q^{22k}) = r_[1,0,11](n) − r_[3,2,4](n),
  with the representation numbers counted in the box |x|, |y| ≤ 8, which contains every representation (box_1_0_11,
  box_3_2_4 by LibThetaBin.box_gen).  Lean 4 core only, no axioms.
-/
import lib.ThetaBin
import lib.EtaQuotL

namespace LibEta22Theta
open LibConvList LibEtaQuotL

def L : List Fac := [.bin 2 (-1), .bin 4 (-1), .bin 6 (-1), .bin 8 (-1), .bin 10 (-1), .bin 12 (-1), .bin 14 (-1), .bin 16 (-1), .bin 18 (-1), .bin 20 (-1), .bin 22 (-1), .bin 24 (-1), .bin 26 (-1), .bin 28 (-1), .bin 30 (-1), .bin 32 (-1), .bin 34 (-1), .bin 36 (-1), .bin 38 (-1), .bin 40 (-1), .bin 42 (-1), .bin 44 (-1), .bin 46 (-1), .bin 48 (-1), .bin 50 (-1), .bin 52 (-1), .bin 54 (-1), .bin 56 (-1), .bin 58 (-1), .bin 22 (-1), .bin 44 (-1)]

def cs : List Int := [1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, -1, 0, 0, 0, -1, 0]

set_option maxRecDepth 100000 in
theorem coefs : prodGL 60 [1] L = cs := by decide +kernel

theorem coef (extra : List Fac) (hx : AllGtF 59 extra) (t : Nat) (ht : t < 60) :
    prodG (nthD [1]) (L ++ extra) t = nthD cs t := by
  rw [prodG_append, prodG_stable 59 extra _ hx t (Nat.le_of_lt_succ ht),
    ← prodGL_sound 60 L [1] (nthD [1]) (fun _ _ => rfl) t ht, coefs]


open LibThetaBin

def r1 : List Int := thL 1 0 11 8 60

def r2 : List Int := thL 3 2 4 8 60

theorem box_1_0_11 (x y : Int) (n : Nat) (h : Qf 1 0 11 x y = (n : Int)) (hn : n < 60) : y.natAbs ≤ 2 ∧ x.natAbs ≤ 7 :=
  box_gen 1 0 11 1 11 44 rfl rfl rfl x y n h 7 2
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))

theorem box_3_2_4 (x y : Int) (n : Nat) (h : Qf 3 2 4 x y = (n : Int)) (hn : n < 60) : y.natAbs ≤ 4 ∧ x.natAbs ≤ 4 :=
  box_gen 3 2 4 3 4 44 rfl rfl rfl x y n h 4 4
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide))

set_option maxRecDepth 100000 in
theorem weight1 : decide (
    2 * nthD cs 0 = nthD r1 1 - nthD r2 1 ∧
    2 * nthD cs 1 = nthD r1 2 - nthD r2 2 ∧
    2 * nthD cs 2 = nthD r1 3 - nthD r2 3 ∧
    2 * nthD cs 3 = nthD r1 4 - nthD r2 4 ∧
    2 * nthD cs 4 = nthD r1 5 - nthD r2 5 ∧
    2 * nthD cs 5 = nthD r1 6 - nthD r2 6 ∧
    2 * nthD cs 6 = nthD r1 7 - nthD r2 7 ∧
    2 * nthD cs 7 = nthD r1 8 - nthD r2 8 ∧
    2 * nthD cs 8 = nthD r1 9 - nthD r2 9 ∧
    2 * nthD cs 9 = nthD r1 10 - nthD r2 10 ∧
    2 * nthD cs 10 = nthD r1 11 - nthD r2 11 ∧
    2 * nthD cs 11 = nthD r1 12 - nthD r2 12 ∧
    2 * nthD cs 12 = nthD r1 13 - nthD r2 13 ∧
    2 * nthD cs 13 = nthD r1 14 - nthD r2 14 ∧
    2 * nthD cs 14 = nthD r1 15 - nthD r2 15 ∧
    2 * nthD cs 15 = nthD r1 16 - nthD r2 16 ∧
    2 * nthD cs 16 = nthD r1 17 - nthD r2 17 ∧
    2 * nthD cs 17 = nthD r1 18 - nthD r2 18 ∧
    2 * nthD cs 18 = nthD r1 19 - nthD r2 19 ∧
    2 * nthD cs 19 = nthD r1 20 - nthD r2 20 ∧
    2 * nthD cs 20 = nthD r1 21 - nthD r2 21 ∧
    2 * nthD cs 21 = nthD r1 22 - nthD r2 22 ∧
    2 * nthD cs 22 = nthD r1 23 - nthD r2 23 ∧
    2 * nthD cs 23 = nthD r1 24 - nthD r2 24 ∧
    2 * nthD cs 24 = nthD r1 25 - nthD r2 25 ∧
    2 * nthD cs 25 = nthD r1 26 - nthD r2 26 ∧
    2 * nthD cs 26 = nthD r1 27 - nthD r2 27 ∧
    2 * nthD cs 27 = nthD r1 28 - nthD r2 28 ∧
    2 * nthD cs 28 = nthD r1 29 - nthD r2 29 ∧
    2 * nthD cs 29 = nthD r1 30 - nthD r2 30 ∧
    2 * nthD cs 30 = nthD r1 31 - nthD r2 31 ∧
    2 * nthD cs 31 = nthD r1 32 - nthD r2 32 ∧
    2 * nthD cs 32 = nthD r1 33 - nthD r2 33 ∧
    2 * nthD cs 33 = nthD r1 34 - nthD r2 34 ∧
    2 * nthD cs 34 = nthD r1 35 - nthD r2 35 ∧
    2 * nthD cs 35 = nthD r1 36 - nthD r2 36 ∧
    2 * nthD cs 36 = nthD r1 37 - nthD r2 37 ∧
    2 * nthD cs 37 = nthD r1 38 - nthD r2 38 ∧
    2 * nthD cs 38 = nthD r1 39 - nthD r2 39 ∧
    2 * nthD cs 39 = nthD r1 40 - nthD r2 40 ∧
    2 * nthD cs 40 = nthD r1 41 - nthD r2 41 ∧
    2 * nthD cs 41 = nthD r1 42 - nthD r2 42 ∧
    2 * nthD cs 42 = nthD r1 43 - nthD r2 43 ∧
    2 * nthD cs 43 = nthD r1 44 - nthD r2 44 ∧
    2 * nthD cs 44 = nthD r1 45 - nthD r2 45 ∧
    2 * nthD cs 45 = nthD r1 46 - nthD r2 46 ∧
    2 * nthD cs 46 = nthD r1 47 - nthD r2 47 ∧
    2 * nthD cs 47 = nthD r1 48 - nthD r2 48 ∧
    2 * nthD cs 48 = nthD r1 49 - nthD r2 49 ∧
    2 * nthD cs 49 = nthD r1 50 - nthD r2 50 ∧
    2 * nthD cs 50 = nthD r1 51 - nthD r2 51 ∧
    2 * nthD cs 51 = nthD r1 52 - nthD r2 52 ∧
    2 * nthD cs 52 = nthD r1 53 - nthD r2 53 ∧
    2 * nthD cs 53 = nthD r1 54 - nthD r2 54 ∧
    2 * nthD cs 54 = nthD r1 55 - nthD r2 55 ∧
    2 * nthD cs 55 = nthD r1 56 - nthD r2 56 ∧
    2 * nthD cs 56 = nthD r1 57 - nthD r2 57 ∧
    2 * nthD cs 57 = nthD r1 58 - nthD r2 58 ∧
    2 * nthD cs 58 = nthD r1 59 - nthD r2 59) = true := by decide +kernel

end LibEta22Theta

#print axioms LibEta22Theta.coefs
#print axioms LibEta22Theta.coef
#print axioms LibEta22Theta.box_1_0_11
#print axioms LibEta22Theta.box_3_2_4
#print axioms LibEta22Theta.weight1

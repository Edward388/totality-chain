/-
  lib/QuintZ.lean — T46 shared library (G1087k): the three m-sums Z_s of the quintuple regrouping.

  Z_s W = Σ_{|m|≤W} (−1)^m P^{B_s m}:
    z1_eq_z0     Z₁ = Z₀                       (B₁ m = B₀ (−m); reflection)
    z2_zero      Z₂ = 0  if P^{6(W+1)W} = 0    (pairing m ↔ 1 − m, through the two halves; exact, no division by 2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintSplit

namespace LibQuintZ
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibZSum LibZSplit LibQuintTerm LibQBinom

variable {R : Type} (K : CRing R) (P : R)

def Z (B : Int → Nat) (W : Nat) : R := zs K (fun m => K.mul (sg K m) (pw K P (B m))) W

theorem B1_neg (m : Int) : B1 m = B0 (-m) := by
  apply nat_eq
  rw [c_B1, c_B0]; lib_int

theorem z1_eq_z0 (W : Nat) : Z K P B1 W = Z K P B0 W := by
  unfold Z
  rw [← zs_neg K (fun m => K.mul (sg K m) (pw K P (B0 m))) W]
  unfold zs
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (sg K _) (pw K P (B1 _)) = K.mul (sg K (- _)) (pw K P (B0 (- _)))
    rw [sg_neg, B1_neg]) _

theorem B2_neg (i : Nat) : B2 (- Int.ofNat (i + 1)) = B2 (Int.ofNat (i + 2)) := by
  apply nat_eq
  rw [c_B2, c_B2]; show 6 * -(Int.ofNat i + 1) * (-(Int.ofNat i + 1) - 1) = 6 * (Int.ofNat i + 2) * (Int.ofNat i + 2 - 1); lib_int

theorem sg_neg_succ (i : Nat) : sg K (- Int.ofNat (i + 1)) = K.neg (sg K (Int.ofNat (i + 2)) : R) := by
  rw [sg_neg]
  show pw K (K.neg K.one) (i + 1) = K.neg (pw K (K.neg K.one) (i + 2))
  show pw K (K.neg K.one) (i + 1) = K.neg (K.mul (pw K (K.neg K.one) (i + 1)) (K.neg K.one))
  lib_ring

theorem z2_zero (V : Nat) (hz : pw K P (B2 (Int.ofNat (V + 2))) = K.zero) : Z K P B2 (V + 1) = K.zero := by
  let g : Int → R := fun m => K.mul (sg K m) (pw K P (B2 m))
  have hneg : sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng (V + 1))
      = K.neg (K.add (sum (toSemi K) (fun i => g (Int.ofNat (i + 2))) (rng V)) (g (Int.ofNat (V + 2)))) := by
    rw [sum_ext (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (fun i => K.neg (g (Int.ofNat (i + 2)))) (fun i => by
      show K.mul (sg K (- Int.ofNat (i + 1))) (pw K P (B2 (- Int.ofNat (i + 1)))) = K.neg (K.mul (sg K (Int.ofNat (i + 2))) (pw K P (B2 (Int.ofNat (i + 2)))))
      rw [sg_neg_succ, B2_neg]; lib_ring) _, sum_neg K, sum_rng_succ (toSemi K) _ V]
    rfl
  have hpos : sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (V + 1 + 1))
      = K.add (g (Int.ofNat 0)) (K.add (g (Int.ofNat 1)) (sum (toSemi K) (fun i => g (Int.ofNat (i + 2))) (rng V))) := by
    rw [sum_head K _ (V + 1), sum_head K _ V]
  have g0 : g (Int.ofNat 0) = K.one := by show K.mul K.one K.one = K.one; lib_ring
  have g1 : g (Int.ofNat 1) = K.neg K.one := by show K.mul (K.mul K.one (K.neg K.one)) K.one = K.neg K.one; lib_ring
  have gV : g (Int.ofNat (V + 2)) = K.zero := by show K.mul _ (pw K P (B2 (Int.ofNat (V + 2)))) = K.zero; rw [hz]; lib_ring
  unfold Z
  rw [zs_halves K _ (V + 1)]
  show K.add (sum (toSemi K) (fun i => g (Int.ofNat i)) (rng (V + 1 + 1))) (sum (toSemi K) (fun i => g (- Int.ofNat (i + 1))) (rng (V + 1))) = K.zero
  rw [hpos, hneg, g0, g1, gV]
  lib_ring

end LibQuintZ

#print axioms LibQuintZ.z1_eq_z0
#print axioms LibQuintZ.z2_zero

#print axioms LibQuintZ.B1_neg
#print axioms LibQuintZ.B2_neg
#print axioms LibQuintZ.sg_neg_succ

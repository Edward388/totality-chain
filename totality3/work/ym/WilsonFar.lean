/-
  ym/WilsonFar — T45, MK-start: the Wilson coefficient at a far level against a product of two coefficients below half of it.
  ym/RowLow.row_half needs x_S small against x_a x_b for every row n = a + b ≤ S.  With t ≤ T, h = 32 T and S = 2 h the two ratio
  bounds (m+2) A_{m+1} ≤ t A_m (ym/WilsonGood) and t A_m ≤ (m+2+t) A_{m+1} (ym/WilsonLow), A_m = c_m/(m+1), give one estimate for
  all rows with an exponential gain:
    mid        32^k A_{h+k} A_0 ≤ 17^k A_h A_k for k ≤ h
    A_le       A_h ≤ A_a for a ≤ h
    far_small  **32^h c_{2h} c_0 ≤ (2h+1) 17^h c_a c_b for all a, b ≤ h**, for every truncation N with 2t ≤ N + 2
  Lean 4 core only, no axioms.
-/
import ym.WilsonLow
import ym.VThetaLo

namespace WilsonFar

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp WilsonTuranF

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem A_nn (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m N : Nat) :
    O.le K.zero (A K O F t m N) := by
  unfold A
  rw [ev_pL]
  exact O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht0 h1 _) (OneFactor.sum_nn K O _ (fun k =>
    O.mul_nonneg _ _ (WilsonLow.alpha_nn K O F h1 h10 _ k) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 k)) _)

theorem nat_step (T k : Nat) (hT : 1 ≤ T) (hk : k + 1 ≤ 32 * T) : 32 * (k + 2 + T) ≤ 17 * (32 * T + k + 2) := by
  have a : 15 * (k + 1) ≤ 15 * (32 * T) := Nat.mul_le_mul (Nat.le_refl 15) hk
  have b0 : 32 * 1 ≤ 32 * T := Nat.mul_le_mul (Nat.le_refl 32) hT
  have b : 15 ≤ 32 * T := Nat.le_trans (by decide) b0
  have s := Nat.add_le_add_right (Nat.add_le_add a b) (17 * k + 34 + 32 * T)
  have e1 : 32 * (k + 2 + T) = 15 * (k + 1) + 15 + (17 * k + 34 + 32 * T) := by lib_nat
  have e2 : 17 * (32 * T + k + 2) = 15 * (32 * T) + 32 * T + (17 * k + 34 + 32 * T) := by lib_nat
  rw [e1, e2]
  exact s

/-- **the exponential gain between the levels h and 2h** -/
theorem mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (T N : Nat) (hT : 1 ≤ T)
    (ht : O.le t (cN K T)) (hN : O.le (K.add t t) (cN K (N + 2))) : ∀ k, k ≤ 32 * T →
    O.le (K.mul (pwR K (cN K 32) k) (K.mul (A K O F t (32 * T + k) (N + 1)) (A K O F t 0 (N + 1))))
      (K.mul (pwR K (cN K 17) k) (K.mul (A K O F t (32 * T) (N + 1)) (A K O F t k (N + 1))))
  | 0, _ => O.le_refl _
  | k + 1, hk => by
    have ih := mid h1 h10 t ht0 T N hT ht hN k (Nat.le_of_lt hk)
    have c := fun j => B2Box.cN_nn K O h1 j
    have an := fun j => A_nn K O F h1 h10 t ht0 j (N + 1)
    have pp := AreaLower.pw_nn K O _ (c 17) h1 k
    have rr := AreaLower.pw_nn K O _ (c 32) h1 k
    have up := WilsonGood.A_ratio K O F h1 h10 t ht0 (32 * T + k) (N + 1)
    have lo := WilsonLow.A_low K O F h1 h10 t ht0 k N hN
    have nat := cN_mono K O h1 _ _ (nat_step T k hT hk)
    rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, cN_add K (k + 2) T] at nat
    have p : YMChain.Pos K O (cN K (32 * T + k + 2)) := pos_of_ge_one K O h1 h10 _ (Nat.succ_le_succ (Nat.zero_le _))
    have w1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 32) ht0) (UVRec.to_sub K O _ _ ih)
    have w2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 32) rr) (an 0)) (UVRec.to_sub K O _ _ up)
    have w3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 32) pp) (an (32 * T))) (UVRec.to_sub K O _ _ lo)
    have w4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 32) pp) (an (32 * T))) (an (k + 1)))
      (UVRec.to_sub K O _ _ ht)
    have w5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ pp (an (32 * T))) (an (k + 1))) (UVRec.to_sub K O _ _ nat)
    show O.le (K.mul (K.mul (pwR K (cN K 32) k) (cN K 32)) (K.mul (A K O F t (32 * T + k + 1) (N + 1)) (A K O F t 0 (N + 1))))
      (K.mul (K.mul (pwR K (cN K 17) k) (cN K 17)) (K.mul (A K O F t (32 * T) (N + 1)) (A K O F t (k + 1) (N + 1))))
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ p
    refine O.le_trans _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ w1 w2) w3) w4) w5)
      (TripleE.le_of_eq' K O _ _ ?_)
    generalize A K O F t (32 * T + k + 1) (N + 1) = u1
    generalize A K O F t (32 * T + k) (N + 1) = u0
    generalize A K O F t (32 * T) (N + 1) = v
    generalize A K O F t (k + 1) (N + 1) = z1
    generalize A K O F t k (N + 1) = z0
    generalize A K O F t 0 (N + 1) = a0
    generalize pwR K (cN K 17) k = g1
    generalize pwR K (cN K 32) k = g2
    generalize cN K (32 * T + k + 2) = q
    generalize cN K (k + 2) = d
    generalize cN K T = e
    generalize cN K 17 = m
    generalize cN K 32 = n
    lib_ring

theorem A_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (N : Nat)
    (hN : O.le (K.add t t) (cN K (N + 2))) (a h : Nat) (hh : a ≤ h) : O.le (A K O F t h (N + 1)) (A K O F t a (N + 1)) := by
  induction hh with
  | refl => exact O.le_refl _
  | @step m _ ih => exact O.le_trans _ _ _ (WilsonANonT.A_anti_big K O F h1 h10 t ht0 m N hN) ih

theorem A_le_c (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (m N : Nat) :
    O.le (A K O F t m N) (cS K O F t m N) := by
  rw [cS_eq K O F h1 h10 t m N]
  refine UVRec.of_cert K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 m) (A_nn K O F h1 h10 t ht0 m N)) ?_
  show K.add (K.mul (K.add K.one (cN K m)) (A K O F t m N)) (K.neg (A K O F t m N)) = _
  generalize A K O F t m N = a
  generalize cN K m = c
  lib_ring

/-- **one estimate for all rows below S = 2h = 64 T** -/
theorem far_small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (T N : Nat) (hT : 1 ≤ T)
    (ht : O.le t (cN K T)) (hN : O.le (K.add t t) (cN K (N + 2))) (a b : Nat) (ha : a ≤ 32 * T) (hb : b ≤ 32 * T) :
    O.le (K.mul (pwR K (cN K 32) (32 * T)) (K.mul (cS K O F t (32 * T + 32 * T) (N + 1)) (cS K O F t 0 (N + 1))))
      (K.mul (K.mul (cN K (32 * T + 32 * T + 1)) (pwR K (cN K 17) (32 * T))) (K.mul (cS K O F t a (N + 1)) (cS K O F t b (N + 1)))) := by
  have c := fun j => B2Box.cN_nn K O h1 j
  have an := fun j => A_nn K O F h1 h10 t ht0 j (N + 1)
  have m := mid K O F h1 h10 t ht0 T N hT ht hN (32 * T) (Nat.le_refl _)
  have la := O.le_trans _ _ _ (A_le K O F h1 h10 t ht0 N hN a _ ha) (A_le_c K O F h1 h10 t ht0 a (N + 1))
  have lb := O.le_trans _ _ _ (A_le K O F h1 h10 t ht0 N hN b _ hb) (A_le_c K O F h1 h10 t ht0 b (N + 1))
  have w := O.mul_nonneg _ _ (c (32 * T + 32 * T + 1)) (AreaLower.pw_nn K O _ (c 17) h1 (32 * T))
  have ca := WilsonGood.cS_nn K O F h1 h10 t ht0 a (N + 1)
  have s1 := O.mul_nonneg _ _ (c (32 * T + 32 * T + 1)) (UVRec.to_sub K O _ _ m)
  have s2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w (an (32 * T))) (UVRec.to_sub K O _ _ la)
  have s3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ w ca) (UVRec.to_sub K O _ _ lb)
  rw [cS_eq K O F h1 h10 t (32 * T + 32 * T) (N + 1), cS_eq K O F h1 h10 t 0 (N + 1), show 0 + 1 = 1 from rfl, cN_one]
  refine UVRec.of_cert K O _ _ _ (UVRec.nn_add K O _ _ (UVRec.nn_add K O _ _ s1 s2) s3) ?_
  generalize A K O F t (32 * T + 32 * T) (N + 1) = u
  generalize A K O F t (32 * T) (N + 1) = v
  generalize A K O F t 0 (N + 1) = a0
  generalize cS K O F t a (N + 1) = x
  generalize cS K O F t b (N + 1) = y
  generalize pwR K (cN K 17) (32 * T) = g1
  generalize pwR K (cN K 32) (32 * T) = g2
  generalize cN K (32 * T + 32 * T + 1) = q
  lib_ring

end WilsonFar

#print axioms WilsonFar.nat_step
#print axioms WilsonFar.mid
#print axioms WilsonFar.A_le
#print axioms WilsonFar.far_small

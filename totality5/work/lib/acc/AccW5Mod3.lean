/-
  lib/acc/AccW5Mod3.lean — T46 shared library, P vs NP cell 5' (round 1599, route F12 step 6): **NeedW5 3**, the
  S5-d target for gates of modulus 3. For every K, C, d0 there is m ≥ 1 such that no layered circuit of ACC gates of
  modulus 3 with at most d0 layers and C · m^K wires computes the reachability bits of m-layer width-5 graphs.
  Route: AccW5ParF.w5_parF turns such a circuit into a parity formula of depth ≤ 1 + 3 d0 and size
  ≤ (67 (C m^K + 1))^d0 in the shape of Smolensky's bound AccF3Lower.smol_lower; with m = 2 m′ and
  m′ = 16 ((2T)^H + 1)², H = 1 + 3 d0, the bound gives 3^T ≤ 4 · size ≤ A (T + 1)^b, and poly_lt (an exponential
  beats every polynomial, from AccPolyExp.poly_exp) picks T with A (T + 1)^b < 3^T.
  This is a stepping stone: the target of the cell is NeedW5 M for the composite moduli M = M′!.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5ParF
import lib.acc.AccF3Lower
import lib.acc.AccPolyExp
import lib.acc.AccW5Need
import lib.acc.AccGoodSeed

namespace LibAccW5Mod3
open Found.Pnp815 LibAccW5ParF
open LibAccW5SplitG (CompG AccG w5_monoG)
open LibAccEwParam (pow_mul' mul_pow' pow_add' pow_le_exp one_le_pow)
open LibAccPolyExp (poly_exp succ_le_pw)

/-- **an exponential beats every polynomial.** -/
theorem poly_lt (A b : Nat) : ∃ T, 1 ≤ T ∧ A * (T + 1) ^ b < 3 ^ T := by
  refine ⟨2 * (A * (b + 1) ^ (b + 1) + 1), ?_, ?_⟩
  · exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_mul_of_pos_left _ (by decide))
  · generalize hN : A * (b + 1) ^ (b + 1) = N
    have hP := poly_exp (b + 1) (Nat.zero_lt_succ b) (2 * (N + 1))
    have h1 : (2 * (N + 1) + 1) ^ b ≤ (2 * (N + 1) + 1) ^ (b + 1) :=
      pow_le_exp (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ b)
    have e : ∀ Y, A * ((b + 1) ^ (b + 1) * Y) = A * (b + 1) ^ (b + 1) * Y := fun Y => by
      generalize (b + 1) ^ (b + 1) = q; lib_nat
    have h2 : A * (2 * (N + 1) + 1) ^ b ≤ N * 2 ^ (2 * (N + 1)) := by
      have h3 := Nat.mul_le_mul_left A (Nat.le_trans h1 hP)
      rw [e, hN] at h3
      exact h3
    have e2 : 2 ^ (2 * (N + 1)) = 4 ^ (N + 1) := (pow_mul' 2 2 (N + 1)).symm
    have e3 : 3 ^ (2 * (N + 1)) = 9 ^ (N + 1) := (pow_mul' 3 2 (N + 1)).symm
    have h8 : 2 ^ (N + 1) * 4 ^ (N + 1) ≤ 9 ^ (N + 1) := by
      rw [← mul_pow']
      exact LibAccSig3Poly.powL (by decide : 2 * 4 ≤ 9) (N + 1)
    have hlt : N < 2 ^ (N + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ N)) (succ_le_pw (N + 1))
    have hpos : 0 < 4 ^ (N + 1) := one_le_pow 4 (by decide) (N + 1)
    rw [e2] at h2
    rw [e3]
    exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le (LibAccGoodSeed.mul_lt_right hlt hpos) h8)

/-- half the number of layers used for a given T. -/
def mh (d0 T : Nat) : Nat := 16 * (((T + T) ^ (1 + 3 * d0) + 1) * ((T + T) ^ (1 + 3 * d0) + 1))

/-- the constant and the exponent of the polynomial bound. -/
def cA (K C d0 : Nat) : Nat := 4 * (67 * (C + 1) * (128 * (2 ^ (1 + 3 * d0) * 2 ^ (1 + 3 * d0))) ^ K) ^ d0
def eB (K d0 : Nat) : Nat := (1 + 3 * d0 + (1 + 3 * d0)) * K * d0

theorem one_le_mh (d0 T : Nat) : 1 ≤ mh d0 T :=
  Nat.le_trans (by decide : 1 ≤ 16 * (1 * 1))
    (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.le_add_left 1 _) (Nat.le_add_left 1 _)))

theorem nb (H T : Nat) : (T + T) ^ H + 1 ≤ 2 * (2 ^ H * (T + 1) ^ H) := by
  have h1 : (T + T) ^ H ≤ 2 ^ H * (T + 1) ^ H := by
    rw [← mul_pow']
    exact LibAccSig3Poly.powL (Nat.le_trans (Nat.le_of_eq (by lib_nat : T + T = 2 * T)) (Nat.mul_le_mul_left 2 (Nat.le_succ T))) H
  have h2 : 1 ≤ 2 ^ H * (T + 1) ^ H :=
    Nat.mul_le_mul (one_le_pow 2 (by decide) H) (one_le_pow (T + 1) (Nat.le_add_left 1 T) H)
  have e : 2 * (2 ^ H * (T + 1) ^ H) = 2 ^ H * (T + 1) ^ H + 2 ^ H * (T + 1) ^ H := by
    generalize 2 ^ H * (T + 1) ^ H = q; lib_nat
  rw [e]; exact Nat.add_le_add h1 h2

/-- **the number of layers is polynomial in T.** -/
theorem n_le (d0 T : Nat) : mh d0 T + mh d0 T ≤
    128 * (2 ^ (1 + 3 * d0) * 2 ^ (1 + 3 * d0)) * (T + 1) ^ (1 + 3 * d0 + (1 + 3 * d0)) := by
  have h := nb (1 + 3 * d0) T
  have hsq := Nat.mul_le_mul h h
  have e1 : mh d0 T + mh d0 T = 32 * (((T + T) ^ (1 + 3 * d0) + 1) * ((T + T) ^ (1 + 3 * d0) + 1)) := by
    show 16 * _ + 16 * _ = _
    generalize ((T + T) ^ (1 + 3 * d0) + 1) * ((T + T) ^ (1 + 3 * d0) + 1) = q; lib_nat
  rw [e1, pow_add' (T + 1)]
  generalize (T + T) ^ (1 + 3 * d0) + 1 = a at hsq ⊢
  generalize 2 ^ (1 + 3 * d0) = p at hsq ⊢
  generalize (T + 1) ^ (1 + 3 * d0) = r at hsq ⊢
  have e2 : 2 * (p * r) * (2 * (p * r)) = 4 * ((p * p) * (r * r)) := by lib_nat
  rw [e2] at hsq
  exact Nat.le_trans (Nat.mul_le_mul_left 32 hsq) (Nat.le_of_eq (by lib_nat))

/-- **the size bound is polynomial in T.** -/
theorem size_le (K C d0 T : Nat) :
    4 * (67 * (C * (mh d0 T + mh d0 T) ^ K + 1)) ^ d0 ≤ cA K C d0 * (T + 1) ^ eB K d0 := by
  have hn := n_le d0 T
  show _ ≤ 4 * (67 * (C + 1) * (128 * (2 ^ (1 + 3 * d0) * 2 ^ (1 + 3 * d0))) ^ K) ^ d0 * (T + 1) ^ eB K d0
  generalize 128 * (2 ^ (1 + 3 * d0) * 2 ^ (1 + 3 * d0)) = c at hn ⊢
  generalize hZ : (T + 1) ^ (1 + 3 * d0 + (1 + 3 * d0)) = Z at hn
  have hnK : (mh d0 T + mh d0 T) ^ K ≤ c ^ K * Z ^ K := by
    rw [← mul_pow']; exact LibAccSig3Poly.powL hn K
  have hc1 : 1 ≤ c ^ K * Z ^ K := by
    have hn1 : 1 ≤ mh d0 T + mh d0 T := Nat.le_trans (one_le_mh d0 T) (Nat.le_add_right _ _)
    exact Nat.le_trans (one_le_pow _ hn1 K) hnK
  have hW : 67 * (C * (mh d0 T + mh d0 T) ^ K + 1) ≤ 67 * (C + 1) * c ^ K * Z ^ K := by
    have h1 : C * (mh d0 T + mh d0 T) ^ K + 1 ≤ C * (c ^ K * Z ^ K) + c ^ K * Z ^ K :=
      Nat.add_le_add (Nat.mul_le_mul_left C hnK) hc1
    have e : 67 * (C * (c ^ K * Z ^ K) + c ^ K * Z ^ K) = 67 * (C + 1) * c ^ K * Z ^ K := by
      generalize c ^ K = u; generalize Z ^ K = v; lib_nat
    exact Nat.le_trans (Nat.mul_le_mul_left 67 h1) (Nat.le_of_eq e)
  have hd := LibAccSig3Poly.powL hW d0
  have e3 : (67 * (C + 1) * c ^ K * Z ^ K) ^ d0 = (67 * (C + 1) * c ^ K) ^ d0 * (Z ^ K) ^ d0 := mul_pow' _ _ d0
  have e4 : (Z ^ K) ^ d0 = (T + 1) ^ eB K d0 := by
    rw [← hZ, pow_mul', pow_mul']
    show (T + 1) ^ ((1 + 3 * d0 + (1 + 3 * d0)) * (K * d0)) = (T + 1) ^ ((1 + 3 * d0 + (1 + 3 * d0)) * K * d0)
    have e : (1 + 3 * d0 + (1 + 3 * d0)) * (K * d0) = (1 + 3 * d0 + (1 + 3 * d0)) * K * d0 := by lib_nat
    rw [e]
  rw [e3, e4] at hd
  have e5 : 4 * ((67 * (C + 1) * c ^ K) ^ d0 * (T + 1) ^ eB K d0) = 4 * (67 * (C + 1) * c ^ K) ^ d0 * (T + 1) ^ eB K d0 := by
    generalize (67 * (C + 1) * c ^ K) ^ d0 = u; generalize (T + 1) ^ eB K d0 = v; lib_nat
  exact Nat.le_trans (Nat.mul_le_mul_left 4 hd) (Nat.le_of_eq e5)

/-- **Smolensky applied to a W5 circuit of modulus 3.** -/
theorem smol_w5 (K C d0 T : Nat) (hT : 1 ≤ T)
    (hC : CompG (AccG 3) (mh d0 T + mh d0 T) d0 (C * (mh d0 T + mh d0 T) ^ K)) :
    3 ^ T ≤ 4 * (67 * (C * (mh d0 T + mh d0 T) ^ K + 1)) ^ d0 := by
  obtain ⟨k, hk⟩ := Nat.le.dest (one_le_mh d0 T)
  have en : mh d0 T + mh d0 T = (k + k) + 2 := by rw [← hk]; lib_nat
  have hC' : CompG (AccG 3) ((k + k) + 2) d0 (C * (mh d0 T + mh d0 T) ^ K) := by rw [← en]; exact hC
  obtain ⟨K', F, hm, hK, hd, hs, hev⟩ := w5_parF (k + k) d0 _ hC'
  have hf : ∀ y : List Bool, y.length = mh d0 T + mh d0 T → evA (LibAccEwAF2.asgB y) F = LibAccF3Par.parX y := by
    intro y hy
    rw [hev, ← en, ← hy]
    exact par_asg y
  have hD : 16 * (((T + T) ^ dpA F + 1) * ((T + T) ^ dpA F + 1)) ≤ 3 * mh d0 T + 1 := by
    have hp : (T + T) ^ dpA F ≤ (T + T) ^ (1 + 3 * d0) :=
      pow_le_exp (Nat.le_trans hT (Nat.le_add_left T T)) hd
    exact Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul (Nat.succ_le_succ hp) (Nat.succ_le_succ hp)))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) (Nat.le_succ _))
  exact Nat.le_trans (LibAccF3Lower.smol_lower (mh d0 T) K' T hT F hm hK hf hD) (Nat.mul_le_mul_left 4 hs)

/-- **NeedW5 3: no small W5 circuits of ACC gates of modulus 3.** -/
theorem need_w5_3 : LibAccW5Need.NeedW5 3 := by
  intro K C d0
  obtain ⟨T, hT, hlt⟩ := poly_lt (cA K C d0) (eB K d0)
  refine ⟨0, mh d0 T + mh d0 T, Nat.le_trans (one_le_mh d0 T) (Nat.le_add_right _ _), fun hC => ?_⟩
  have e1 : (mh d0 T + mh d0 T) ^ (0 + 1) = mh d0 T + mh d0 T := by rw [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [e1] at hC
  have hC' : CompG (AccG 3) (mh d0 T + mh d0 T) d0 (C * (mh d0 T + mh d0 T) ^ K) :=
    w5_monoG (AccG 3) _ _ _ _ _ hC (Nat.le_of_eq (Nat.one_mul d0))
      (Nat.le_of_eq (show 1 * (C * (mh d0 T + mh d0 T) ^ K) = _ from Nat.one_mul _))
  have h := Nat.le_trans (smol_w5 K C d0 T hT hC') (size_le K C d0 T)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h hlt)

end LibAccW5Mod3

#print axioms LibAccW5Mod3.poly_lt
#print axioms LibAccW5Mod3.one_le_mh
#print axioms LibAccW5Mod3.nb
#print axioms LibAccW5Mod3.n_le
#print axioms LibAccW5Mod3.size_le
#print axioms LibAccW5Mod3.smol_w5
#print axioms LibAccW5Mod3.need_w5_3
